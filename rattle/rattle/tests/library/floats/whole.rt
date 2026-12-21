// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::hint::black_box;

macro_rules! show {
    ($T:ident, $values:expr) => {
        for x in $values {
            let x: $T = black_box(x);
            let ways = [x.floor(), x.ceil(), x.trunc(), x.round(), x.round_ties_even()];
            println!("{:?} {:?}", x, ways);
            assert_eq!(ways.map(<$T>::is_sign_negative), [x.is_sign_negative(); 5]);
        }
        assert!(black_box(<$T>::NAN).round().is_nan() && black_box(<$T>::NAN).floor().is_nan());
    };
}

fn main() {
    show!(f64, [0.0, -0.0, 0.5, -0.5, 1.5, -1.5, 2.5, -2.5, 0.49999999999999994, -0.7, 3.2, 5e-324]);
    show!(f64, [4503599627370495.5, 4503599627370497.0, -9007199254740993.0, f64::MAX, f64::INFINITY]);
    show!(f32, [0.0, -0.0, 0.5, -0.5, 1.5, -1.5, 2.5, -2.5, 0.49999997, -0.7, 3.2, 1e-45]);
    show!(f32, [8388607.5, 8388609.0, -16777216.0, f32::MIN, f32::NEG_INFINITY]);
}
