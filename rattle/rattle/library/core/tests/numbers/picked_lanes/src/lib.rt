// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total code picks lanes, and casts them to floats.

#![total]

use core::simd::prelude::*;

pub fn even_lanes(lanes: u32x8) -> u32x4 {
    simd_swizzle!(lanes, [0, 2, 4, 6])
}

pub fn last_of_both(first: u32, second: u32) -> u32
    ensures { result ≡ second }
{
    simd_swizzle!(u32x2::from_array([0, first]), u32x2::from_array([0, second]), [1, 3])[1]
}

pub fn first_twice(first: u8) -> u8
    ensures { result ≡ first }
{
    u8x4::from_array([first, 0, 0, 0]).swizzle([0, 0])[1]
}

pub fn at_most_one(lanes: u32x4) -> f64x4 {
    lanes.cast::<f32>().cast::<f64>().simd_min(f64x4::splat(1.0))
}
