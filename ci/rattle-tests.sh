#!/bin/bash
# Runs Rattle's tests and the compiler's own proofs, as rattle/README.md lists them, with the compiler
# in rattle/build/rattle. Extra arguments go to every bazel command, for example --config=cache.
set -euo pipefail

cd "$(git -C "$(dirname "$0")" rev-parse --show-toplevel)/rattle"
[[ -x build/rattle ]] || { echo "error: no compiler in rattle/build/rattle; run ci/compiler.sh first" >&2; exit 1; }

bazel test "$@" --define checked=off //...
bazel test "$@" //compiler:proved //compiler:verdicts
