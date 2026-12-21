// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `specs/Allows.antt` limits an `asm fn`, so that callers with a limit can call it.

#[total]
asm fn same(x: u8) -> u8
    ensures { result ≡ x }
    for "x86-64-v3" { specs.copy }
{
    x
}

fn listed(x: u8) -> u8
    ensures { result ≡ x }
{
    same(x)
}

fn limited(x: u8) -> u8
    ensures { result ≡ x }
    spec { λ run. limited_to (λ _ _. no_effects) this-clauses run }
{
    same(x)
}

fn main() -> u8
    ensures { result ≡ 0 }
{
    limited(listed(0))
}
