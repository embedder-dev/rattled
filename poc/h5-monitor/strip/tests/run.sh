#!/bin/bash
# The stripper's golden tests: each golden/*.rt strips to its .rs, which rustc compiles, and each
# line of refused/cases.txt (a reason, a tab, a source line) is refused for that reason.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
strip=$here/../strip.py
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
failed=0
for source in "$here"/golden/*.rt; do
  expected=${source%.rt}.rs
  python3 -I "$strip" "$source" "$work/out.rs"
  if ! diff -u "$expected" "$work/out.rs"; then
    echo "FAIL: $source does not strip to $expected" >&2
    failed=1
  fi
  if [[ $(wc -l < "$source") != $(wc -l < "$work/out.rs") ]]; then
    echo "FAIL: $source changes its number of lines" >&2
    failed=1
  fi
  rustc --edition 2021 --crate-type lib --emit metadata -o "$work/out.rmeta" "$work/out.rs" || { echo "FAIL: rustc refuses $expected" >&2; failed=1; }
done
while IFS=$'\t' read -r reason source; do
  printf '%s\n' "$source" > "$work/case.rt"
  if message=$(python3 -I "$strip" --check "$work/case.rt" 2>&1); then
    echo "FAIL: accepted: $source" >&2
    failed=1
  elif [[ $message != *"$reason"* ]]; then
    echo "FAIL: $source was refused for another reason: $message" >&2
    failed=1
  fi
done < "$here/refused/cases.txt"
[[ $failed == 0 ]] && echo "strip tests: all passed"
exit "$failed"
