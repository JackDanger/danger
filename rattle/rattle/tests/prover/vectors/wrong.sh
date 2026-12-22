#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The program is proved, and isn't with a wrong lane-wise contract or a wrong body.
source "$(dirname "$0")/../steps.sh"
library=core

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
}

here=$(dirname "$0")
core=$here/../../../library/core
step logic core "${logic[@]}"
step interface core "$core/src/lib.rt"
proving_step contracts core "$core/src/lib.rt" $(find -L "$core/specs" -name '*.antt' -printf '--antt %P=%p\n') \
  $(find -L "$core/proofs" -path '*/proofs/Impls*.antt' -printf '--antt ../proofs/%P=%p\n')

# Proves `matching` after this edit to its source.
prove() {
  local source=(--interface "$work/core.interface" --contracts "$work/core.contracts" "$work/main.rt")
  sed "$1" "$here/src/main.rt" > "$work/main.rt"
  proving_step contracts vectors "${source[@]}" --antt "Lib.antt=$here/specs/Lib.antt" &&
    proving_step theorem vectors "${source[@]}" --contracts "$work/vectors.contracts" \
      --antt "Lib.antt=$here/proofs/Lib.antt" --only matching
}

# Takes an edit, and words that its errors have.
refused() {
  if ! fails prove "$1" || ! grep -qF -- "$2" "$work/errors"; then
    echo "after $1, expected an error with: $2"
    cat "$work/errors"
    exit 1
  fi
}

prove ''
refused 's/bytes.now i byte/bytes.now (15 - i) byte/' 'matching-returns'
refused 's/i < 16/i < 17/' 'matching-returns'
refused 's/simd_eq/simd_ne/' 'matching-returns'
refused 's/16 ≤ length/15 ≤ length/' 'allowed'
