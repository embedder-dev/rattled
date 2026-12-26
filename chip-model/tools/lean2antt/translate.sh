#!/bin/bash
# Translates a built Lean project of chip-model to AnTT, with the translator in antt/mathlib/tools
# (its README has the design), and writes the AnTT library's modules to OUT/src. OUT's project file
# is written by hand: it names the library NAME and mounts std and native.
#   translate.sh PROJECT NAME ROOTS OUT
# PROJECT is a Lake project that has been built, NAME the library's name in AnTT, and ROOTS a file
# with the Lean constants to translate, one on each line, with all that they use. Each root must
# check in AnTT, or this fails. ANTT_HOME is antt's folder (default: the one in this repository).
# WORK, if set, keeps the translator's work there.
set -euo pipefail
[ $# -eq 4 ] || { sed -n '2,/^set/s/^# \?//p' "$0" | sed '$d' >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
project=$(cd "$1" && pwd) name=$2 roots=$(realpath "$3") out=$(realpath -m "$4")
antt=$(cd "${ANTT_HOME:-$here/../../../antt}" && pwd)
tools=$antt/mathlib/tools tr=$antt/mathlib/tools/translate
work=${WORK:-$(mktemp -d)}
mkdir -p "$work"; work=$(cd "$work" && pwd)
rm -rf "$work"/{lean,out,base,tree,top,cache,statements} "$work"/*.dump

cd "$project"
lean=$(lean --print-prefix)/bin/lean
[[ $("$lean" --version) == *"version 4.35.0,"* ]] || { echo "the translator needs Lean 4.35.0, and $project has $("$lean" --version)" >&2; exit 2; }
LEAN_PATH=$work/lean:$project/.lake/build/lib/lean
for dir in $(python3 -c 'import json; [print(p["dir"]) for p in json.load(open("lake-manifest.json"))["packages"] if p["type"] == "path"]'); do
  LEAN_PATH+=:$(cd "$dir" && pwd)/.lake/build/lib/lean
done
export LEAN_SYSROOT=$(lean --print-prefix) LEAN_PATH LEAN_STACK_SIZE_KB=2000000 TR_THREADS=${JOBS:-$(nproc)}
ulimit -s hard
export PATH=$antt/target/release:$PATH

echo "== build the translator"
mkdir -p "$work/lean"
(cd "$tr/lean" && "$lean" -c "$work/lean/Dump.c" Dump.lean && "${lean}c" -O2 -o "$work/lean/dump" "$work/lean/Dump.c" dump.c)
cargo build --release --offline --quiet --manifest-path "$tr/Cargo.toml" --target-dir "$work/target"
cp -rL "$tr/base" "$work/base"
(cd "$work/base" && "$lean" -o "$work/lean/TrOv.olean" TrOv.lean)

echo "== dump and translate"
mapfile -t names < <(grep -v '^\s*\(#\|$\)' "$roots")
modules=$(python3 -c 'import sys, tomllib; [print(l["name"]) for l in tomllib.load(open("lakefile.toml", "rb"))["lean_lib"]]' | head -1)
"$work/lean/dump" "$work/overrides.dump" -a TrOv
"$work/lean/dump" "$work/lean.dump" -i "$modules" $(printf -- '-r %s ' "${names[@]}")
mkdir "$work/out"
TR_OV=$work/overrides.dump "$work/target/release/tr" run "$work/lean.dump" "$work/out" "$work/base"

echo "== check"
(cd "$work" && python3 "$tools/check.py" "$work" "$antt" "${names[@]}")

echo "== write $out"
rm -rf "$out/src"; mkdir -p "$out"
cp -r "$work/tree/src" "$out/src"
python3 "$here/rename.py" "$out/src" "$name"
