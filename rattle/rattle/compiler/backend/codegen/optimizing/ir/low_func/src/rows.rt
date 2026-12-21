// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reading a row of a function's tables.

ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS, INSTS };
ghost { from native.List use get_or };

use wide_low::Rows;

pub fn inst<I, K>(f: &Rows<I, K>, k: usize) -> &I
    requires { k < INSTS }
    ensures { ((d : I) → result.now ≡ get_or f.now.insts k d) × (length f.now.insts ≡ INSTS) }
{
    let rows: &[I] = &f.insts;
    &rows[k]
}

pub fn block<I, K>(f: &Rows<I, K>, b: usize) -> &K
    requires { b < BLOCKS }
    ensures { ((d : K) → result.now ≡ get_or f.now.blocks b d) × (length f.now.blocks ≡ BLOCKS) }
{
    let rows: &[K] = &f.blocks;
    &rows[b]
}
