#!/bin/bash
# Downloads the compiled Rattle compiler for x86-64 Linux to rattle/build/rattle, so you don't have
# to build it from source. Its licenses and notices go to rattle/build/notices.
#
#   ./get-compiler.sh               the compiler (46 MB)
#   ./get-compiler.sh --prechecked  also the results of checking the logic and the standard library
#                                   (583 MB), for builds with --define checked=take
#
# Each download has to match its sha256 below. RELEASE_URL replaces where they come from.
set -euo pipefail
cd "$(dirname "$0")"

release=${RELEASE_URL:-https://github.com/embedder-dev/rattled/releases/download/compiler-1}
logic=11927d874786ff9e36f7e1cd
compiler=rattle-x86_64-linux.tar.gz
compiler_sum=b4a9b8ebefb5607e2b0782aabc845bff2e49ed27929bdbff946bbf5a8f8b8511
checked=checked.tar.gz
checked_sum=a621f841696fba997ada0a546916eddfacce1710cf2ece7a7f8b3121d02522f1

prechecked=false
case ${1:-} in
  '') ;;
  --prechecked) prechecked=true ;;
  *) echo "usage: ./get-compiler.sh [--prechecked]" >&2; exit 2 ;;
esac

if [[ $(uname -sm) != "Linux x86_64" ]]; then
  echo "error: the compiled compiler is for x86-64 Linux, and this is $(uname -sm)" >&2
  exit 1
fi

# A compiler refuses any logic but the one that it was built with. A download without git's history can't tell.
if key=$(bazel/compiler-key.sh --logic 2> /dev/null) && [[ $key != "$logic" ]]; then
  echo "error: this tree's logic ($key) isn't the compiler's ($logic)." >&2
  echo "Build the compiler from source, as rattle/README.md says." >&2
  exit 1
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# get FILE SHA256
get() {
  echo "Downloading $1"
  curl --fail --location --show-error --silent --retry 3 --output "$work/$1" "$release/$1"
  if ! sha256sum --check --status <<< "$2  $work/$1"; then
    echo "error: $1 doesn't have the sha256 that get-compiler.sh gives" >&2
    exit 1
  fi
}

get "$compiler" "$compiler_sum"
if $prechecked; then get "$checked" "$checked_sum"; fi

mkdir -p rattle/build
rm -rf rattle/build/notices
tar -xzf "$work/$compiler" --no-same-owner -C rattle/build
echo "The compiler is in rattle/build/rattle."
if $prechecked; then
  rm -rf rattle/build/checked
  tar -xzf "$work/$checked" --no-same-owner -C rattle/build
  echo "The checked results are in rattle/build/checked. Build with --define checked=take to use them."
fi
