// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Casts with floats, their `min` and `max`, and `simd_swizzle!` agree with scalar code.

#![dialect(Rust)]

use std::array::from_fn;
use std::simd::prelude::*;

const LANES: [f64; 8] = [0.0, -0.0, 300.5, -2.5, 1e300, f64::NEG_INFINITY, f64::NAN, 16777217.0];

fn is_same(x: f64, y: f64) -> bool {
    x.is_nan() && y.is_nan() || x.to_bits() == y.to_bits()
}

fn main() {
    let (wide, other) = (f64x8::from_array(LANES), f64x8::from_array(LANES).reverse());
    let narrow = wide.cast::<f32>();
    for i in 0..8 {
        let (x, y) = (LANES[i], LANES[7 - i]);
        assert!(is_same(narrow[i] as f64, x as f32 as f64));
        assert!(is_same(narrow.cast::<f64>()[i], x as f32 as f64));
        assert!(is_same(wide.simd_min(other)[i], x.min(y)) && is_same(wide.simd_max(other)[i], x.max(y)));
    }
    assert!(wide.cast::<u8>().to_array() == from_fn(|i| LANES[i] as u8));
    assert!(narrow.cast::<i32>().to_array() == from_fn(|i| LANES[i] as f32 as i32));
    assert!(wide.cast::<u64>().cast::<f32>().to_array() == from_fn(|i| LANES[i] as u64 as f32));
    assert!(wide.cast::<i64>().cast::<f64>().to_array() == from_fn(|i| LANES[i] as i64 as f64));

    let (low, high) = (u8x4::from_array([0, 1, 2, 3]), u8x4::from_array([4, 5, 6, 7]));
    assert!(simd_swizzle!(low, [3, 3]).to_array() == [3, 3]);
    assert!(simd_swizzle!(low, high, [7, 0, 4, 3, 1, 1, 6, 2]).to_array() == [7, 0, 4, 3, 1, 1, 6, 2]);
}
