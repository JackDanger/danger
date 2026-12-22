// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A total caller can take blocks, cast and compute exactly.

#![total]

ghost { from Rattle.core.specs.Numbers.Lanes use InEachLane, NoneIs };

use core::simd::ToBytes;
use core::simd::prelude::*;

pub fn upper(words: u32x8) -> u32x4
    ensures { result ≡ take 4 (drop 4 words) }
{
    words.extract::<4, 4>()
}

pub fn within_halves(table: u8x32, order: u8x32) -> u8x32 {
    table.swizzle_dyn_within::<16>(order)
}

pub fn there_and_back(halves: u16x8) -> u16x8
    ensures { result ≡ halves }
{
    halves.cast_signed().cast_unsigned()
}

pub fn bytes(words: i32x4) -> u8x16 {
    words.to_le_bytes()
}

pub fn checked_sum(a: u8x16, b: u8x16) -> u8x16
    requires { InEachLane (λ x y. x + y < 2 ^ 8) a b }
{
    a.strict_add(b)
}

pub fn free_difference(a: u8x16, b: u8x16) -> u8x16
    requires { InEachLane (λ x y. y ≤ x) a b }
{
    unsafe { a.unchecked_sub(b) }
}

pub fn shares(totals: u32x4, counts: u32x4) -> u32x4
    requires { NoneIs 0 counts }
{
    totals / counts
}

pub fn moved(from: &[u32], to: &mut [u32])
    requires { (8 ≤ length from.now) × (8 ≤ length to.old) }
    ensures { to.new ≡ take 8 from.now ++ drop 8 to.old }
{
    unsafe { u32x8::from_slice_unchecked(from).copy_to_slice_unchecked(to) }
}
