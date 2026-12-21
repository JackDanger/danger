// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The smallest `asm fn`. `../variants.sh` gives its reference effects, which have to be refused.

#[total]
asm fn same(x: u8) -> u8
    ensures { result ≡ x }
    for "x86-64-v3" { specs.copy }
{
    x
}

fn main() -> u8
    ensures { result ≡ 0 }
{
    same(0)
}
