// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Definitions of functions that have clauses about IO, or a spec.

#[unsafe(defines(passes::quiet))]
fn quiet() -> u8 {
    8
}

#[unsafe(defines(passes::halve))]
fn halve(value: u8) -> u8 {
    value / 2
}

fn main() -> u8
    always io { ⊥ }
    ensures io { result ≡ 4 }
{
    passes::halve(passes::quiet())
}
