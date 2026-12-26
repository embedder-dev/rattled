#!/bin/bash
# Checks the monitor: the stripper's tests, the subset, rustc's builds for x86 and the H563, the
# proofs, and the differential between the proved binary and rustc's on the corpus.
#   check.sh [BAZEL FLAGS..]
set -euo pipefail
cd "$(dirname "$0")"

strip/tests/run.sh
rust/gen.sh
(cd rust && cargo build --release --quiet)
(cd mcu && cargo build --release --quiet)

if [[ ! -x ../../rattle/build/rattle ]]; then
  echo "warning: no Rattle compiler in rattle/build/rattle, so the proofs and the differential are skipped" >&2
  exit 0
fi
bazel build "$@" //...
corpus=$(mktemp)
trap 'rm -f "$corpus" "$corpus".*' EXIT
python3 -I vectors/gen.py 42 100000 > "$corpus"
bazel-bin/host/host < "$corpus" > "$corpus.proved"
rust/target/release/runner < "$corpus" > "$corpus.rustc"
if ! cmp -s "$corpus.proved" "$corpus.rustc"; then
  diff "$corpus.proved" "$corpus.rustc" | head -20 >&2
  echo "error: the proved binary and rustc's disagree on the corpus" >&2
  exit 1
fi
echo "differential: the proved binary and rustc's agree on $(wc -l < "$corpus.proved") steps"
