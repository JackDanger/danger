// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#[unsafe(defines(low::next))]
pub fn public(value: u8) -> u8 {
    value
}

#[unsafe(defines(low::next))]
fn claims(value: u8) -> u8
    ensures { result ≡ value }
{
    value
}

#[unsafe(defines(low::next))]
struct Next;

#[global_allocator]
fn allocator() {}
