#!/bin/bash
# The cache of the slow, rarely changed parts of a compiler rebuild, for rattle/bootstrap/steps.sh as $BOOTSTRAP_CACHE:
# antt (stage 0) and the image that links antt into the compiler, which takes Cargo most of a rebuild.
# Each is stored under a hash of all that it's built from, in the shared store beside the compilers.
#
#   bazel/bootstrap-cache.sh get KIND KEY FILE   writes FILE, or exits 3 if none is stored
#   bazel/bootstrap-cache.sh put KIND KEY FILE   stores FILE (CI on main only)
#
# What it fetches is linked into the compiler, so it's trusted as a stored compiler is: only main writes it.
# ci/compiler.sh uses it only to rebuild a compiler, never to bootstrap one from AnTT.
set -euo pipefail

root=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
bucket=$(sed -nE 's|^common:cache --remote_cache=https://storage.googleapis.com/([^/]+)/.*|\1|p' "$root/bazel/shared.bazelrc")
action=${1:-} kind=${2:-} key=${3:-} file=${4:-}
[[ $action =~ ^(get|put)$ && $kind =~ ^[a-z]+$ && $key =~ ^[0-9a-f]+$ && -n $file ]] || {
  sed -n '2,8p' "$0" | sed 's/^# \{0,1\}//' >&2
  exit 2
}
object=gs://$bucket/compiler/artifacts/$kind/$key
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

case $action in
  get)
    gcloud storage ls "$object/$kind" > /dev/null 2>&1 || exit 3
    gcloud storage cp --quiet "$object/$kind" "$object/$kind.sha256" "$tmp/"
    (cd "$tmp" && sha256sum --check --quiet "$kind.sha256")
    install -D -m 755 "$tmp/$kind" "$file"
    ;;
  put)
    cp "$file" "$tmp/$kind"
    (cd "$tmp" && sha256sum "$kind" > "$kind.sha256")
    gcloud storage cp --quiet "$tmp/$kind" "$tmp/$kind.sha256" "$object/"
    echo "Cached the $kind under key $key"
    ;;
esac
