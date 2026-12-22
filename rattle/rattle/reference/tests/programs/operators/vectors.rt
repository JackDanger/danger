// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 16

use core::simd::prelude::*;

fn main() -> u8 {
    let a = i16x4::from_array([1, -2, 3, -2]);
    let negative = a.simd_lt(i16x4::splat(0));
    let doubled = negative.select(a, a + a).to_array();
    negative.to_bitmask() as u8 + doubled[2] as u8
}
