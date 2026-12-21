// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proved code reads the constants of a known impl, and passes impls that have some.

use digits::{Integer, digits_of};

#[derive(Clone, Copy)]
struct Bit;

impl Integer for Bit {
    const DIGITS: u8 = 1;

    fn digits(&self) -> u8 {
        Self::DIGITS
    }
}

fn main() -> u8
    ensures { result ≡ types.impl-Integer-for-Bit-DIGITS + 10 }
{
    let bit = Bit;
    digits_of(&bit);
    digits_of(&1u8);
    Bit::DIGITS + Bit::BASE
}
