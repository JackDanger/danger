// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a proof can learn from parsing a float, or from rounding its digits.

#![total]

use core::str::print_float::{MOST_DIGITS, Magnitude, ONES};

fn a_tenth() -> f64
    ensures { result ≡ specs.f64.from_bits 0x3fb9_9999_9999_999a }
{
    match "0.1".parse::<f64>() {
        Ok(number) => number,
        Err(_) => 0.0,
    }
}

/// It is halfway between two floats, so it goes to the even one.
fn a_tie() -> f64
    ensures { result ≡ specs.f64.from_bits 0xc340_0000_0000_0000 }
{
    match "-9007199254740993".parse::<f64>() {
        Ok(number) => number,
        Err(_) => 0.0,
    }
}

fn lacks_exponent() -> bool
    ensures { result ≡ true }
{
    match "1e".parse::<f32>() {
        Ok(_) => false,
        Err(_) => true,
    }
}

/// It is halfway between 0.12 and 0.13.
fn two_places(buffer: &mut [u8; MOST_DIGITS]) -> usize
    ensures { drop result buffer.new ≡ [ 49, 50 ] }
{
    Magnitude::of(0.125).spell_rounded(ONES + 2, buffer)
}
