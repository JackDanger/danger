#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# cut.sh ids|buckets: cuts the compiler's hashes short. Run it at the root of a copy of the workspace.
set -euo pipefail

# edit FILE OLD NEW
edit() {
    local text
    text=$(< "compiler/$1")
    [[ $text == *"$2"* ]] || { echo "compiler/$1 no longer has: $2" >&2; exit 1; }
    printf '%s\n' "${text/"$2"/"$3"}" > "compiler/$1"
}

# to_two_bits FILE EXPRESSION
to_two_bits() {
    edit "$1" "$2" "($2) % 4"
}

case $1 in
ids)
    # Every id in the test's crates has 14 bits. The library's stay whole, or it would always be refused.
    edit base/src/item.rt 'let hash = bytes.iter()' '
        let is_root = hash == FNV_OFFSET_BASIS
            && (bytes.starts_with(b"app") || bytes.starts_with(b"low") || bytes.starts_with(b"side"));
        let ones = if is_root || hash >= !0x3fff { !0x3fff } else { 0 };
        let hash = bytes.iter()'
    edit base/src/item.rt 'hash_byte(hash, 0xff)' 'hash_byte(hash, 0xff) | ones'
    ;;
buckets)
    to_two_bits base/src/item_index.rt 'id.to_bits().wrapping_mul(0x9e37_79b9_7f4a_7c15) / 0x1_0000_0000'
    to_two_bits backend/abi/layout/src/concrete.rt '(mixed.wrapping_mul(ODD) >> 32) as usize'
    to_two_bits pool/parallel/src/shards.rt 'key.to_bits().wrapping_mul(0x9e37_79b9_7f4a_7c15)'
    to_two_bits resolve/src/definitions/index.rt 'trait_id.map_or(0, |id| id.to_bits()) ^ spread'
    # No choice of names gives two traits one list of `NEEDS`.
    edit traits/src/impls.rt 'trait_id.to_bits().rotate_left(32)' \
        '(trait_id.to_bits().rotate_left(32) & if head == NEEDS { !0 } else { 3 })'
    to_two_bits traits/src/impls.rt 'hash / 0x200_0000_0000'
    to_two_bits types/src/head.rt '(bits % 0x1_0000_0000) as u32'
    edit types/src/interner.rt $'    summary\n}' $'    summary % 4\n}'
    ;;
*) exit 2 ;;
esac
