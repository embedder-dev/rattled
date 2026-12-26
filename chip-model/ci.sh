#!/bin/bash
# Builds every Lake project in chip-model/ with warnings as errors. Installs elan if it's missing;
# each project's lean-toolchain then picks its Lean.
set -euo pipefail

elan_version=v4.1.2
cd "$(dirname "$0")"

mapfile -t projects < <(find . \( -name .lake -prune \) -o \( -name lakefile.lean -o -name lakefile.toml \) -printf '%h\n' | sort -u)
if [[ ${#projects[@]} == 0 ]]; then
  echo "chip-model has no Lake project yet, so there is nothing to build."
  exit 0
fi

if ! command -v lake > /dev/null; then
  curl -sSfL "https://raw.githubusercontent.com/leanprover/elan/$elan_version/elan-init.sh" -o "${TMPDIR:-/tmp}/elan-init.sh"
  sh "${TMPDIR:-/tmp}/elan-init.sh" -y --default-toolchain none --no-modify-path
  export PATH=$HOME/.elan/bin:$PATH
  [[ -n ${GITHUB_PATH:-} ]] && echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
fi

# Lean generated from Arm's manual and the manual itself must never be committed (tools/armspec/README.md).
if hits=$(git ls-files -- '*.pdf' '*/Generated.lean' '*/Generated.lean.report.md' '*/spec.json' | grep .); then
  echo "$hits" >&2
  echo "error: these files come from Arm's manual and must stay local" >&2
  exit 1
fi

# armspec's Lean project imports Generated.lean, so build it from the synthetic fixture first.
echo "::group::armspec fixture pipeline"
tools/armspec/tests/test_pipeline.sh
echo "::endgroup::"

echo "::group::svd2model tests and regenerated register descriptions"
python3 tools/svd2model/tests/test_svd2model.py
for regen in chips/*/desc/regen.sh; do
  dir=$(dirname "$(dirname "$regen")")
  generated() { find "$dir/desc" "$dir"/lean/*/Desc -type f -print0 | sort -z | xargs -0 sha256sum; }
  before=$(generated)
  "$regen"
  if ! changed=$(diff <(echo "$before") <(generated)); then
    echo "$changed" >&2
    echo "error: $dir differs from what $regen generates; run it and commit the result" >&2
    exit 1
  fi
done
echo "::endgroup::"

for project in "${projects[@]}"; do
  echo "::group::lake build --wfail in chip-model/${project#./}"
  (cd "$project" && lake build --wfail)
  echo "::endgroup::"
done

# A chip's desc/errata.json is what its Lean model prints (docs/hal/halgen-input.md).
for errata in chips/*/desc/errata.json; do
  [[ -e $errata ]] || continue
  dir=$(dirname "$(dirname "$errata")")
  if ! changed=$(diff "$errata" <(cd "$dir/lean" && lake exe errata)); then
    echo "$changed" >&2
    echo "error: $errata differs from what lake exe errata prints in $dir/lean; run it and commit the result" >&2
    exit 1
  fi
done

# AnTT twins: check every antt-project.json here. AnTT comes from ANTT_HOME, or is built from this
# repository's antt/ (about 20 minutes cold; the workflow caches antt/target).
mapfile -t antt_projects < <(find . \( -name .lake -prune \) -o -name antt-project.json -printf '%h\n' | sort -u)
if [[ ${#antt_projects[@]} -gt 0 ]]; then
  if [[ -z ${ANTT_HOME:-} ]]; then
    ANTT_HOME=$(cd ../antt && pwd)
    echo "::group::cargo build --release -p antt -p antt-core"
    (cd "$ANTT_HOME" && cargo build --release -p antt -p antt-core)
    echo "::endgroup::"
  fi
  antt_bin=$ANTT_HOME/bin
  [[ -x $antt_bin/antt ]] || antt_bin=$ANTT_HOME/target/release
  ln -sfn "$ANTT_HOME/lib" antt.lib
  # AnTT that tools/lean2antt translates from a Lean model: translate it again, and fail if it differs.
  for roots in chips/*/lean2antt.txt; do
    [[ -e $roots ]] || continue
    dir=$(dirname "$roots")
    echo "::group::translate $dir/lean to AnTT"
    name=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["name"])' "$dir/antt/antt-project.json")
    fresh=$(mktemp -d)/antt
    ANTT_HOME=$ANTT_HOME tools/lean2antt/translate.sh "$dir/lean" "$name" "$roots" "$fresh"
    if ! changed=$(diff -r --brief "$dir/antt/src" "$fresh/src"); then
      echo "$changed" >&2
      echo "error: $dir/antt differs from what tools/lean2antt/translate.sh writes; run it and commit the result" >&2
      exit 1
    fi
    echo "::endgroup::"
  done
  for project in "${antt_projects[@]}"; do
    src=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1])).get("src", "src"))' "$project/antt-project.json")
    echo "::group::antt check in chip-model/${project#./}"
    (cd "$project" && "$antt_bin/antt" check "$src")
    echo "::endgroup::"
  done
fi

