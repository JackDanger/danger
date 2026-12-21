// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a caller learns from the contracts, with a tactic alone.

#![total]

ghost { from Rattle.core.specs.Numbers.Simd use floats, replicate };
ghost { from RattleIeee.Arithmetic use mul_add };
ghost { from RattleIeee.Float use binary32 };

use core::simd::StdFloat;
use core::simd::prelude::*;

pub fn narrow(mask: mask8x16) -> u16 {
    mask.to_bitmask() as u16
}

pub fn first_match(bytes: &[u8; 16], matches: mask8x16) -> u8 {
    match matches.first_set() {
        Some(index) => bytes[index],
        None => 0,
    }
}

pub fn sum() -> u32
    ensures { result ≡ 12 }
{
    (u32x4::splat(1) + u32x4::splat(2)).reduce_sum()
}

pub fn fused(x: f32, y: f32, z: f32) -> f32x4
    ensures { floats result ≡ replicate 4 (mul_add binary32 x y z) }
{
    f32x4::splat(x).mul_add(f32x4::splat(y), f32x4::splat(z))
}

pub fn all_equal() -> bool
    ensures { result ≡ true }
{
    u8x4::splat(1).simd_eq(u8x4::splat(1)).all()
}

pub fn reversed(last: u32) -> u32
    ensures { result ≡ last }
{
    u32x4::from_array([0, 0, 0, last]).reverse()[0]
}

pub fn interleaved(other: u8) -> u8
    ensures { result ≡ other }
{
    u8x2::from_array([1, 2]).interleave(u8x2::from_array([3, other])).1[1]
}

pub fn past_the_end(bytes: &[u8]) -> u8
    ensures { result ≡ 7 }
{
    u8x1::gather_or(bytes, usizex1::from_array([bytes.len()]), u8x1::from_array([7]))[0]
}
