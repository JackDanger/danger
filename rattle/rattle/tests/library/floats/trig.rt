// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::f64::consts::{FRAC_PI_2, PI};

/// A NaN may have any bits.
fn show(double: f64, single: f32) {
    if double.is_nan() && single.is_nan() {
        print!("NaN ");
    } else {
        print!("{:x}/{:x} ", double.to_bits(), single.to_bits());
    }
}

const SPECIAL: [f64; 7] = [
    0.0,
    -0.0,
    1.0,
    -1.0,
    f64::INFINITY,
    f64::NEG_INFINITY,
    f64::NAN,
];

macro_rules! one {
    ($name:ident: $($x:expr),*) => {
        for x in SPECIAL.into_iter().chain([$($x),*]) {
            show(x.$name(), (x as f32).$name());
        }
        println!();
    };
}

fn main() {
    // Each quarter turn, and both sides of each seam between reductions.
    one!(sin: 1e-40, 0.2, 0.25, 0.5, 2.0, -4.0, 5.5, PI, 99999999.9, 1e8, 999999999.9, 1e9, 1e22, -3e38);
    one!(cos: 1e-40, 0.2, 0.25, 0.5, 2.0, -4.0, 5.5, FRAC_PI_2, 99999999.9, 1e8, 999999999.9, 1e9, 1e22, -3e38);
    one!(tan: 1e-40, 0.2, 0.25, 0.5, 2.0, -4.0, 5.5, PI, 99999999.9, 1e8, 999999999.9, 1e9, 1e22, -3e38);
    one!(asin: 1e-40, 0.05, 0.5, -0.75, 0.9999999, 1.5);
    one!(acos: 1e-40, 0.05, 0.5, -0.625, 0.9999999, 1.5);
    one!(atan: 1e-40, 0.05, 0.2, 0.3, 0.5, 0.6, -0.75, 0.9, 3.0, -20.0, 1e30);
    for y in SPECIAL {
        for x in SPECIAL {
            show(y.atan2(x), (y as f32).atan2(x as f32));
        }
        println!();
    }

    println!("{:?} {:?}", 2.0f64.sin_cos(), (-4.0f32).sin_cos());
    println!("{:?} {:?}", f64::MAX.sin_cos(), f64::MIN.tan());
    println!("{:?} {:?} {:?}", f64::MAX.atan2(1e308), 5e-324f64.atan2(-1e-323), 1e-300f64.atan2(1e300));

    // No float is closer to an odd multiple of pi / 2. This is the nearest float to its cosine.
    assert_eq!(f64::from_bits(0x7506_ac5b_262c_a1ff).cos(), -4.687165924254628e-19);
}
