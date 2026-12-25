#!/bin/bash
# Regenerates the STM32H563 register descriptions.
#   desc/regen.sh          model.json merged into the reviewed data file, and Lean from it (no
#                          network; CI runs this and diffs)
#   desc/regen.sh --svd    also the data file, from ST's SVD at the pinned commit (needs network)
set -euo pipefail
cd "$(dirname "$0")"
gen=../../../tools/svd2model/svd2model.py
url=https://raw.githubusercontent.com/modm-io/cmsis-svd-stm32/e79021accd49bf19bd0b16065f5471fb073ff3ac/stm32h5/STM32H563.svd
sha=d2c3ce6b7a516ea882573a3f244cc26c167c3445119ae136ed8414777830766e

if [[ ${1:-} == --svd ]]; then
  svd=$(mktemp -d)/STM32H563.svd
  curl -sSfL "$url" -o "$svd"
  echo "$sha  $svd" | sha256sum -c --quiet
  python3 "$gen" json "$svd" --select select.txt --overrides overrides.json --source "$url" -o registers.json
fi
python3 "$gen" model registers.json --model model.json -o registers.json
python3 "$gen" lean registers.json --namespace Stm32h5.Desc -o ../lean/Stm32h5/Desc/Registers.lean
python3 "$gen" claims registers.json --namespace Stm32h5.Desc -o ../lean/Stm32h5/Desc/Model.lean
