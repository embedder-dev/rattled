#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#
# check.sh FILE... checks that the ELF's debug information has the lines of each crate and the calls
# that were inlined. Those have no symbols, so only the debug information names them.
set -euo pipefail

for file in "$@"; do
  case $file in
    *.elf) elf=$file ;;
  esac
done

for text in \
  example_stepping/src/main.rt \
  example_stepping/src/shapes.rt \
  library/core/src/num/unsigned/arithmetic.rt \
  example_stepping::larger \
  example_stepping::shapes::area \
  wrapping_mul; do
  grep -qaF "$text" "$elf" || {
    echo "FAIL: $elf doesn't name $text" >&2
    exit 1
  }
done
