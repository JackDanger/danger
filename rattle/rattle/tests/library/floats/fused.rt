// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::hint::black_box;

fn main() {
    // The product's low bits survive only if there is one rounding.
    let (x, y) = (black_box(1.0 + f64::EPSILON), black_box(1.0 - f64::EPSILON));
    println!("{:?} {:?}", x.mul_add(y, -1.0), x * y - 1.0);
    let (x, y) = (black_box(1.0 + f32::EPSILON), black_box(1.0 - f32::EPSILON));
    println!("{:?} {:?}", x.mul_add(y, -1.0), x * y - 1.0);

    let x = black_box(3.0f64);
    println!("{:?} {:?} {:?}", x.mul_add(x, x), x.mul_add(2.0, x), 2.0f64.mul_add(x, 0.5));
    assert!(x.mul_add(f64::INFINITY, f64::NEG_INFINITY).is_nan());

    // More values than registers.
    let weights: [f64; 24] = black_box(std::array::from_fn(|i| i as f64 + 0.5));
    let sums = weights.map(|w| w.mul_add(x, w));
    println!("{:?}", sums.iter().zip(weights).fold(0.0, |sum, (s, w)| s.mul_add(w, sum)));
}
