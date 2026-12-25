#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#
# check.sh FILE... checks the bare-metal build's ELF, HEX and verdict.
set -euo pipefail

for file in "$@"; do
  case $file in
    *.elf) elf=$file ;;
    *.hex) hex=$file ;;
    *.verdict.chip) verdict=$file ;;
  esac
done

fail() {
  echo "FAIL: $*" >&2
  exit 1
}

[[ $(head -c 4 "$elf" | od -An -c | tr -d ' ') == '177ELF' ]] || fail "$elf isn't an ELF file"
[[ $(head -c 1 "$hex") == ':' ]] || fail "$hex isn't an Intel HEX file"
[[ $(tail -n 1 "$hex" | tr -d '\r') == ':00000001FF' ]] || fail "$hex doesn't end with its end record"
grep -Eq '^stack [1-9][0-9]* bytes at most, below 0x2003fff8$' "$verdict" || fail "$verdict has no stack bound"
# The table has 16 words, and 131 more for the interrupts of a program that has a handler.
case $verdict in
  *example_interrupt*) line=5 ;;
  *example_timer*) line=42 ;;
  *) line= ;;
esac
if [[ $line ]]; then
  text=0x0800024c
  grep -Eq "^interrupt $line 0x080[0-9a-f]{5}, veneer 0x080[0-9a-f]{5}\$" "$verdict" || fail "$verdict has no handler for line $line"
else
  text=0x08000040
fi
grep -qx "text $text" "$verdict" || fail "$verdict doesn't put .text after the vector table"
case $verdict in
  *sram*)
    grep -qx 'code 0x20000000, in sram' "$verdict" || fail "$verdict doesn't put the code at the start of SRAM1"
    grep -Eq '^main 0x200000[0-9a-f]{2}$' "$verdict" || fail "$verdict doesn't put main in SRAM1" ;;
  *)
    grep -Eq '^main 0x080' "$verdict" || fail "$verdict doesn't put main in flash" ;;
esac
cat "$verdict"
