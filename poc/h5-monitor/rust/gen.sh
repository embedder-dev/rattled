#!/bin/bash
# Writes gen/: each crate of the monitor with its contracts stripped, as a no_std Rust crate.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
rm -rf "$here/gen"
# Each crate, and the crates whose functions it may call.
declare -A deps=([trip]="" [status]="" [monitor]="trip status" [power]="" [clocks]="power")
for crate in trip status monitor power clocks; do
  mkdir -p "$here/gen/$crate/src"
  flags=()
  for dep in ${deps[$crate]}; do
    flags+=(--dep "$root/$dep/src/lib.rt")
  done
  python3 -I "$root/strip/strip.py" "${flags[@]}" --no-std "$root/$crate/src/lib.rt" "$here/gen/$crate/src/lib.rs"
  {
    printf '[package]\nname = "%s"\nversion = "0.0.0"\nedition = "2021"\npublish = false\n' "$crate"
    if [[ -n ${deps[$crate]} ]]; then
      printf '\n[dependencies]\n'
      for dep in ${deps[$crate]}; do
        printf '%s = { path = "../%s" }\n' "$dep" "$dep"
      done
    fi
  } > "$here/gen/$crate/Cargo.toml"
done
