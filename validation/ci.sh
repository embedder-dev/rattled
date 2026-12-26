#!/bin/bash
# The validation checks, run by CI whenever validation/ changes: the format and its tools, the batch stub
# built for QEMU, the self-test cases on QEMU mps2-an505, and a random data-processing smoke run.
# There is no board in CI: silicon runs are manual.
set -euo pipefail
cd "$(dirname "$0")"

need=()
command -v qemu-system-arm > /dev/null || need+=(qemu-system-arm)
command -v arm-none-eabi-gcc > /dev/null || need+=(gcc-arm-none-eabi)
command -v arm-none-eabi-objdump > /dev/null || need+=(binutils-arm-none-eabi)
if [[ ${#need[@]} -gt 0 ]]; then
  echo "::group::apt-get install ${need[*]}"
  sudo apt-get update -qq
  sudo apt-get install -y -qq --no-install-recommends "${need[@]}"
  echo "::endgroup::"
fi

python3 -m venv .venv
.venv/bin/pip install -q -r requirements.txt

export REQUIRE_QEMU=1
.venv/bin/python -m unittest discover -s tests -v
.venv/bin/python -m vcase check isa/selftest.jsonl
