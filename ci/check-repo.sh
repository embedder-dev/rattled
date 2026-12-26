#!/bin/bash
# The quick checks that run on every pull request: the layout, the owners files, the chip-model
# boundary, and the tests of the CI scripts themselves.
set -euo pipefail

cd "$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
failed=0
fail() { echo "error: $*" >&2; failed=1; }

for folder in rattle antt x86-model skills chip-model validation reqproof poc owners; do
  [[ -d $folder ]] || fail "the folder $folder/ is missing"
done
for folder in chip-model validation reqproof poc; do
  [[ -f $folder/README.md ]] || fail "$folder/README.md is missing"
done

python3 ci/owners.py --check || failed=1

# chip-model must build without Rattle, so that it can be split out (owners/chips.toml).
if hits=$(git grep --untracked -n -I -E '(\.\./)+rattle/|\brattle/(compiler|logic|library|bazel)|\bRattle[A-Z][A-Za-z]+\b|\bx64_(backend|refinement)\b' \
  -- 'chip-model/' ':!chip-model/**/*.md' ':!chip-model/*.md'); then
  echo "$hits" >&2
  fail "chip-model/ refers to Rattle above. It may use Lean and AnTT's libraries only."
fi

# The HAL's generated register crates match the chip's description (docs/hal/halgen-input.md).
PYTHONDONTWRITEBYTECODE=1 python3 -m unittest discover -s rattle/library/hal/generator -q || failed=1
for config in rattle/library/chips/*/registers/halgen.json; do
  python3 rattle/library/hal/generator/halgen.py "$config" --check || failed=1
done

ci/tests/run.sh || failed=1
exit "$failed"
