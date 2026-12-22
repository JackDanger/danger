// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Literal indices give what the same indices from a constant give.

use std::simd::Lanes;
use std::simd::prelude::*;

macro_rules! agree {
    ($first:expr, $second:expr, $count:literal, $indices:expr) => {{
        const INDICES: [usize; $count] = $indices;
        let (first, second) = ($first, $second);
        first.shuffle(second, $indices) == first.shuffle(second, INDICES)
    }};
}

fn last_twice<T: Lanes<4> + Lanes<2>>(lanes: Simd<T, 4>) -> Simd<T, 2> {
    lanes.swizzle([3, 3])
}

fn main() -> u8 {
    let bytes = u8x16::from_array([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]);
    let high = bytes + u8x16::splat(16);
    let wide = bytes.shuffle(
        high,
        [
            31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10,
            9, 8, 7, 6, 5, 4, 3, 2, 1, 0,
        ],
    );
    let words = i32x4::from_array([-1, 2, -3, 4]);
    let floats = f64x2::from_array([0.5, -2.0]);

    let all = agree!(bytes, high, 16, [0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23])
        & agree!(bytes, high, 16, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18])
        & agree!(bytes, high, 4, [31, 0, 31, 16])
        & agree!(wide, wide, 8, [63, 32, 31, 0, 7, 7, 40, 9])
        & agree!(words, -words, 8, [7, 6, 5, 4, 3, 2, 1, 0])
        & agree!(floats, floats * floats, 1, [3])
        & (wide[0] == 31)
        & (wide[31] == 0)
        & (i32x4::from_array([5, 6, 7, 8]).swizzle([2, 0]) == i32x2::from_array([7, 5]))
        & (last_twice(words) == i32x2::splat(4));
    if all { 0 } else { 1 }
}
