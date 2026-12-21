#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# check.sh COPY: checks what `frames` printed for the program in this folder.
set -euo pipefail
export DEBUGINFOD_URLS=

llvm-dwarfdump --verify --quiet "$1"

objdump --disassemble --no-show-raw-insn "$1" | sed -En 's/^ *([0-9a-f]+):.*\$(0xabc00.),.*/\2 0x\1/p' |
  while read -r constant address; do
    echo "$constant $(llvm-addr2line --exe "$1" --functions --inlines "$address" | sed -n '1~2 s/.*:://p' | paste -sd ' ')"
  done | LC_ALL=C sort -u | diff "$(dirname "$0")/stacks" -
