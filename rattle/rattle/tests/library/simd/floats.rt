// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each operation on vectors of floats agrees with scalar code, on random lanes.

#![dialect(Rust)]

use std::hint::black_box;
use std::simd::prelude::*;
use std::simd::{Elementary, StdFloat};

const ROUNDS: u32 = 8;
const SPECIAL: [f64; 8] = [
    0.0,
    -0.0,
    0.5,
    -2.5,
    1e-320,
    f64::INFINITY,
    f64::NEG_INFINITY,
    f64::NAN,
];

fn random_word(state: &mut u64) -> u64 {
    *state = state.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(1);
    *state
}

fn random_lane(state: &mut u64) -> f64 {
    let word = random_word(state);
    let choice = (word >> 60) as usize;
    if choice < 8 {
        SPECIAL[choice]
    } else {
        (word >> 24) as i32 as f64 / 1000.0
    }
}

/// Any two NaNs are the same, and the two zeros aren't.
fn is_same(x: f64, y: f64) -> bool {
    x.is_nan() && y.is_nan() || x.to_bits() == y.to_bits()
}

macro_rules! lanes {
    ($a:ident $b:ident: $($vector:expr, |$x:ident, $y:ident| $scalar:expr;)*) => {$(
        let (found, first, second) = ($vector.to_array(), $a.to_array(), $b.to_array());
        for lane in 0..found.len() {
            let ($x, $y) = (first[lane], second[lane]);
            assert!(is_same(found[lane] as f64, $scalar as f64));
        }
    )*};
}

macro_rules! checks {
    ($($name:ident: $T:ident $Vector:ident $N:literal;)*) => {$(
        mod $name {
            use super::*;

            pub fn check(state: &mut u64) {
                let (a, b) = (vector(state), vector(state));
                arithmetic(a, b);
                fused(a, b, vector(state));
                unary(a, b);
                elementary(a, b);
                for scale in [1e-9, 1.0, -20.0, 20.0, 1e7] {
                    elementary(usual_vector(state) * Simd::splat(scale), usual_vector(state));
                }
                for rare in [std::f64::consts::PI, 4.712389, 88.0, -100.0, 1e-40, 8e6, 1e30] {
                    let mut lanes = usual_vector(state).to_array();
                    lanes[1] = rare as $T;
                    elementary(Simd::from_array(lanes), b);
                    elementary(Simd::splat(rare as $T), b);
                }
                elementary(Simd::splat(a.to_array()[0]), b);
                comparisons(a, b);
                reductions(a);
                reductions(Simd::splat(-0.0));
            }

            fn vector(state: &mut u64) -> $Vector {
                let mut lanes = [0.0; $N];
                for lane in 0..$N {
                    lanes[lane] = random_lane(state) as $T;
                }
                Simd::from_array(lanes)
            }

            /// One special lane may send them all the slow way.
            fn usual_vector(state: &mut u64) -> $Vector {
                let mut lanes = [0.0; $N];
                for lane in 0..$N {
                    lanes[lane] = (random_word(state) >> 48) as $T / 8000.0;
                }
                Simd::from_array(lanes)
            }

            fn arithmetic(a: $Vector, b: $Vector) {
                let mut c = a;
                c /= b;
                lanes! { a b:
                    a + b, |x, y| x + y;
                    a - b, |x, y| x - y;
                    a * b, |x, y| x * y;
                    c, |x, y| x / y;
                }
            }

            fn fused(a: $Vector, b: $Vector, c: $Vector) {
                let found = a.mul_add(b, c);
                for lane in 0..$N {
                    assert!(is_same(found[lane] as f64, a[lane].mul_add(b[lane], c[lane]) as f64));
                }
                lanes! { a b:
                    a.mul_add(a, a), |x, _y| x.mul_add(x, x);
                    a.mul_add(Simd::splat(3.0), b), |x, y| x.mul_add(3.0, y);
                    a.mul_add(b, -(a * b)), |x, y| x.mul_add(y, -(x * y));
                }

                // The product's low bits survive only if there is one rounding.
                let (one, small) = ($Vector::splat(1.0), black_box($Vector::splat($T::EPSILON)));
                assert!((one + small).mul_add(one - small, -one) == -(small * small));
            }

            fn unary(a: $Vector, b: $Vector) {
                lanes! { a b:
                    -a, |x, _y| -x;
                    a.abs(), |x, _y| x.abs();
                    a.sqrt(), |x, _y| x.sqrt();
                    a.floor(), |x, _y| x.floor();
                    a.ceil(), |x, _y| x.ceil();
                    a.trunc(), |x, _y| x.trunc();
                    a.round(), |x, _y| x.round();
                }
            }

            fn elementary(a: $Vector, b: $Vector) {
                lanes! { a b:
                    a.exp(), |x, _y| x.exp();
                    a.exp2(), |x, _y| x.exp2();
                    a.ln(), |x, _y| x.ln();
                    a.log2(), |x, _y| x.log2();
                    a.log10(), |x, _y| x.log10();
                    a.sin(), |x, _y| x.sin();
                    a.cos(), |x, _y| x.cos();
                    a.exp_m1(), |x, _y| x.exp_m1();
                    a.sinh(), |x, _y| x.sinh();
                    a.cosh(), |x, _y| x.cosh();
                    a.tanh(), |x, _y| x.tanh();
                    a.ln_1p(), |x, _y| x.ln_1p();
                    a.asinh(), |x, _y| x.asinh();
                    a.acosh(), |x, _y| x.acosh();
                    a.atanh(), |x, _y| x.atanh();
                    a.cbrt(), |x, _y| x.cbrt();
                    a.tan(), |x, _y| x.tan();
                    a.asin(), |x, _y| x.asin();
                    a.acos(), |x, _y| x.acos();
                    a.atan(), |x, _y| x.atan();
                    a.powf(b), |x, y| x.powf(y);
                    a.hypot(b), |x, y| x.hypot(y);
                    a.atan2(b), |x, y| x.atan2(y);
                }
            }

            fn comparisons(a: $Vector, b: $Vector) {
                assert!((a == a) == (a.to_array() == a.to_array()) && (a == b) == (a.to_array() == b.to_array()));

                let (yes, no) = ($Vector::splat(1.0), $Vector::splat(2.0));
                lanes! { a b:
                    a.is_nan().select(yes, no), |x, _y| if x.is_nan() { 1.0 } else { 2.0 };
                    a.simd_eq(b).select(yes, no), |x, y| if x == y { 1.0 } else { 2.0 };
                    a.simd_ne(b).select(yes, no), |x, y| if x != y { 1.0 } else { 2.0 };
                    a.simd_lt(b).select(yes, no), |x, y| if x < y { 1.0 } else { 2.0 };
                    a.simd_le(b).select(yes, no), |x, y| if x <= y { 1.0 } else { 2.0 };
                    a.simd_gt(b).select(yes, no), |x, y| if x > y { 1.0 } else { 2.0 };
                    a.simd_ge(b).select(yes, no), |x, y| if x >= y { 1.0 } else { 2.0 };
                }
            }

            fn reductions(a: $Vector) {
                let (mut sum, mut product): ($T, $T) = (-0.0, 1.0);
                for lane in a.to_array() {
                    sum += lane;
                    product *= lane;
                }
                assert!(is_same(a.reduce_sum() as f64, sum as f64));
                assert!(is_same(a.reduce_product() as f64, product as f64));
            }
        }
    )*};
}

checks! {
    singles: f32 f32x4 4;
    more_singles: f32 f32x8 8;
    most_singles: f32 f32x16 16;
    doubles: f64 f64x4 4;
}

fn main() {
    let state = &mut 1;
    for _ in 0..ROUNDS {
        singles::check(state);
        more_singles::check(state);
        most_singles::check(state);
        doubles::check(state);
    }
}
