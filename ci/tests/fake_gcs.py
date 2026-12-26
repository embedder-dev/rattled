"""A stand-in for Cloud Storage's XML API, kept in a folder, for the tests of ci/pr_cache.py.

    fake_gcs.py FOLDER PORT_FILE
"""

import http.server
import os
import sys

root = sys.argv[1]


class H(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, *args):
        pass

    def p(self):
        return os.path.join(root, self.path.lstrip("/"))

    def send(self, code, data=b""):
        self.send_response(code)
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(data)

    def do_GET(self):
        p = self.p()
        if os.path.isfile(p):
            self.send(200, open(p, "rb").read())
        else:
            self.send(404)

    do_HEAD = do_GET

    def do_PUT(self):
        n = int(self.headers["Content-Length"])
        data = self.rfile.read(n)
        os.makedirs(os.path.dirname(self.p()), exist_ok=True)
        open(self.p(), "wb").write(data)
        self.send(200)


s = http.server.ThreadingHTTPServer(("127.0.0.1", 0), H)
open(sys.argv[2], "w").write(str(s.server_address[1]))
s.serve_forever()
