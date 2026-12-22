// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `asm fn` whose `ensures` is in `Type 1`, with no `requires`.

#![total]

asm fn same<level l>(x: u64) -> u64
where
    l >= 1,
    logic l
    ensures { (P : ℕ → Type 0) → P x → P result }
    for "x86-64-v3" { specs.copy }
{
    x
}

fn main() -> u8 {
    if same(1) == 1 { 7 } else { 0 }
}
