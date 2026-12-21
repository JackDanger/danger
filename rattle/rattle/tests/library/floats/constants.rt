// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

macro_rules! constants {
    ($T:ident $tests:ident $values:ident) => {
        const $tests: [bool; 7] = [
            $T::NAN.is_nan(),
            $T::is_nan(1.0),
            $T::MAX.is_finite(),
            $T::NAN.is_finite(),
            $T::NEG_INFINITY.is_infinite(),
            $T::is_sign_negative(-0.0),
            $T::is_sign_positive(-0.0),
        ];
        const $values: [$T; 14] = [
            $T::copysign(2.0, -0.0),
            $T::min(1.0, $T::NAN),
            $T::max(-1.0, 3.0),
            $T::floor(-1.5),
            $T::ceil(-1.5),
            $T::round(2.5),
            $T::round_ties_even(2.5),
            $T::trunc(-2.7),
            $T::fract(-2.75),
            $T::recip(8.0),
            $T::recip(-0.0),
            $T::to_degrees(1.0),
            $T::to_radians(90.0),
            $T::mul_add(0.1, 10.0, -1.0),
        ];
    };
}

constants!(f32 SINGLE_TESTS SINGLES);
constants!(f64 DOUBLE_TESTS DOUBLES);

fn main() {
    println!("{SINGLE_TESTS:?} {SINGLES:?}");
    println!("{DOUBLE_TESTS:?} {DOUBLES:?}");
}
