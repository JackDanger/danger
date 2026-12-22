// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Vectors divide as their lanes do, and the least number over -1 wraps.

#![dialect(Rust)]

use std::hint::black_box;
use std::simd::prelude::*;

fn main() {
    let a = i8x4::from_array([i8::MIN, -7, 7, 100]);
    let b = black_box(i8x4::from_array([-1, 2, -2, 7]));
    println!("{:?} {:?}", (a / b).to_array(), (a % b).to_array());

    let mut words = u64x2::from_array([u64::MAX, 9]);
    words /= u64x2::from_array([3, 10]);
    println!("{:?}", words.to_array());
    words %= u64x2::splat(1000);
    println!("{:?}", words.to_array());
}
