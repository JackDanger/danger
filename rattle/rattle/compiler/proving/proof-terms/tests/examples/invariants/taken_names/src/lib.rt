// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Code keeps names that clauses otherwise take.

ghost { from Rattle.taken_names.types use MOST };

pub const MOST: u8 = 9;

#[derive(Clone, Copy)]
pub struct Header {
    types: u8,
    result: u8,
    ghost is_ordered: { types ≤ result },
}

pub fn header(types: &u8) -> Header
    requires { types.now ≤ MOST }
    ensures { result.types ≡ types.now }
{
    prove! { types.now ≤ 9 };
    Header { types: *types, result: MOST }
}

pub fn spare(specs: Header) -> u8 {
    specs.result - specs.types
}

pub fn keep(result: Header, count: &mut u8)
    ensures { count.new ≡ 0 }
{
    *count = result.types - result.types;
}

/// Its loop's invariant has the events as `io`, and the variable as `io-2`.
pub fn halve(number: u8) -> u8
    always io { ⊤ }
{
    let mut io = number;
    while io > 1 {
        io /= 2;
    }
    prove! { io ≤ 1 };
    io
}

pub fn three() -> u8
    ensures { result ≡ 3 }
{
    let same = |types: u8| -> u8
        ensures { result ≡ types }
    {
        types
    };
    header(&same(3)).types
}
