// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::simd::prelude::*;

/// A vector's `PartialEq` has a bound with a constant argument.
#[derive(PartialEq)]
struct Group(u8x16);

/// A bit for each of the first 16 bytes that is this one.
#[never_panics]
fn matching(bytes: &[u8], byte: u8) -> u64
    requires { 16 ≤ length bytes.now }
    ensures { (i : ℕ) → i < 16 → specs.test_bit result i ≡ specs.has_at bytes.now i byte }
{
    let group = u8x16::from_slice(bytes);
    group.simd_eq(u8x16::splat(byte)).to_bitmask()
}

fn main() -> u8 {
    let mut bytes = [0; 17];
    bytes[1] = 7;
    bytes[3] = 7;
    bytes[16] = 7;
    if matching(&bytes, 7) == 0b1010 { 10 } else { 1 }
}
