#!/usr/bin/env python3
"""A Bazel HTTP cache on localhost for a pull request's CI jobs (docs/build-cache.md, "A pull request's own cache").

It reads each entry first from the pull request's own space in the bucket, bazel-pr/NUMBER/, and then from main's,
bazel/, and it stores only into the pull request's. So a pull request's later runs take what its earlier runs
checked, failed runs included, while main never reads anything that a pull request wrote, and no pull request
reads another's.

    ci/pr_cache.py serve NUMBER PORT_FILE   serves until killed, and writes its port to PORT_FILE once it listens

It signs in to Cloud Storage with `gcloud auth print-access-token`, as the account that gcloud is signed in as.
That account has to read bazel/ and write bazel-pr/. PR_CACHE_STORAGE (for the tests) replaces
https://storage.googleapis.com.
"""

import http.client
import http.server
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CHUNK = 1 << 20
TOKEN_SECONDS = 40 * 60
PATH = re.compile(r"^/(ac|cas)/([0-9a-f]{64})$")


def bucket():
    with open(os.path.join(ROOT, "bazel", "shared.bazelrc")) as rc:
        for line in rc:
            found = re.match(r"common:cache --remote_cache=https://storage.googleapis.com/([^/]+)/(\S+)$", line.strip())
            if found:
                return found.group(1), found.group(2)
    sys.exit("error: bazel/shared.bazelrc names no remote cache")


class Storage:
    """Cloud Storage's XML API, with a connection per thread and a token shared by all."""

    def __init__(self, endpoint, name):
        self.url = urllib.parse.urlsplit(endpoint)
        self.name = name
        self.token, self.fetched = None, 0.0
        self.lock = threading.Lock()
        self.local = threading.local()

    def authorization(self):
        if self.url.scheme == "http":
            return {}
        with self.lock:
            if time.monotonic() - self.fetched > TOKEN_SECONDS:
                self.token = subprocess.run(
                    ["gcloud", "auth", "print-access-token"], check=True, capture_output=True, text=True
                ).stdout.strip()
                self.fetched = time.monotonic()
            return {"Authorization": "Bearer " + self.token}

    def connection(self, fresh=False):
        if fresh or getattr(self.local, "connection", None) is None:
            kind = http.client.HTTPSConnection if self.url.scheme == "https" else http.client.HTTPConnection
            self.local.connection = kind(self.url.netloc, timeout=300)
        return self.local.connection

    def request(self, method, key, body=None, length=None):
        """Returns the response, whose body the caller reads to the end. Retries once on a dropped connection."""
        path = "%s/%s/%s" % (self.url.path.rstrip("/"), self.name, urllib.parse.quote(key))
        headers = self.authorization()
        if length is not None:
            headers["Content-Length"] = str(length)
        for attempt in range(2):
            connection = self.connection(fresh=attempt > 0)
            try:
                if body is not None:
                    body.seek(0)
                connection.request(method, path, body=body, headers=headers)
                return connection.getresponse()
            except (http.client.HTTPException, OSError):
                connection.close()
                if attempt:
                    raise
        raise AssertionError("unreachable")


def handler(storage, own, main):
    class Handler(http.server.BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *args):
            pass

        def key(self):
            found = PATH.match(self.path)
            if not found:
                self.reply(400)
                return None
            return "%s/%s" % found.groups()

        def reply(self, status, length=0):
            self.send_response(status)
            self.send_header("Content-Length", str(length))
            self.end_headers()

        def find(self, key, method):
            for space in (own, main):
                response = storage.request(method, "%s/%s" % (space, key))
                if response.status == 200:
                    return response
                response.read()
                if response.status != 404:
                    raise OSError("Cloud Storage answered %d for %s/%s" % (response.status, space, key))
            return None

        def serve(self, method):
            key = self.key()
            if key is None:
                return
            try:
                response = self.find(key, method)
            except OSError as error:
                sys.stderr.write("pr_cache: %s\n" % error)
                self.reply(503)
                return
            if response is None:
                self.reply(404)
                return
            length = int(response.getheader("Content-Length", "0"))
            self.send_response(200)
            self.send_header("Content-Length", str(length))
            self.end_headers()
            if method == "HEAD":
                response.read()
                return
            while chunk := response.read(CHUNK):
                self.wfile.write(chunk)

        def do_GET(self):
            self.serve("GET")

        def do_HEAD(self):
            self.serve("HEAD")

        def do_PUT(self):
            key = self.key()
            if key is None:
                return
            with tempfile.TemporaryFile() as body:
                if self.headers.get("Transfer-Encoding", "").lower() == "chunked":
                    while size := int(self.rfile.readline().split(b";")[0], 16):
                        shutil.copyfileobj(_Limited(self.rfile, size), body, CHUNK)
                        self.rfile.readline()
                    self.rfile.readline()
                else:
                    shutil.copyfileobj(_Limited(self.rfile, int(self.headers.get("Content-Length", "0"))), body, CHUNK)
                length = body.tell()
                try:
                    response = storage.request("PUT", "%s/%s" % (own, key), body, length)
                    response.read()
                    status = 200 if response.status == 200 else 503
                except OSError as error:
                    sys.stderr.write("pr_cache: %s\n" % error)
                    status = 503
            self.reply(status)

    return Handler


class _Limited:
    def __init__(self, stream, left):
        self.stream, self.left = stream, left

    def read(self, size=-1):
        if self.left <= 0:
            return b""
        data = self.stream.read(self.left if size < 0 else min(size, self.left))
        self.left -= len(data)
        return data


def main():
    if len(sys.argv) != 4 or sys.argv[1] != "serve" or not sys.argv[2].isdigit():
        sys.exit(__doc__.split("\n\n")[2])
    name, main_space = bucket()
    endpoint = os.environ.get("PR_CACHE_STORAGE", "https://storage.googleapis.com")
    storage = Storage(endpoint, name)
    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler(storage, "bazel-pr/" + sys.argv[2], main_space))
    server.daemon_threads = True
    with open(sys.argv[3] + ".tmp", "w") as port:
        port.write(str(server.server_address[1]))
    os.replace(sys.argv[3] + ".tmp", sys.argv[3])
    server.serve_forever()


if __name__ == "__main__":
    main()
