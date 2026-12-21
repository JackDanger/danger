// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::f32::consts as single;
use std::f64::consts as double;
use std::num::FpCategory;

const BYTES: [u8; 8] = 1.5f64.to_be_bytes();
const NEXT: f32 = 1.0f32.next_up().midpoint(3.0).clamp(0.0, 4.0).algebraic_rem(5.0);

macro_rules! show {
    ($T:ident, $c:ident, $values:expr) => {
        for x in $values {
            println!("{:?} {} {} {:x} {:x}", x.classify(), x.is_normal(), x.is_subnormal(), x.next_up().to_bits(), x.next_down().to_bits());
            assert_eq!(<$T>::from_be_bytes(x.to_be_bytes()).to_bits(), <$T>::from_le_bytes(x.to_ne_bytes()).to_bits());
        }
        for (x, y) in [(7.0, 2.0), (-7.5, 2.0), (-7.5, -2.0), (1.0, 0.0), (-1.0, <$T>::INFINITY)] {
            println!("{:?} {:?} {:?} {:?}", <$T>::div_euclid(x, y), x.rem_euclid(y), x.midpoint(y), x.abs_sub(y));
        }
        assert_eq!(<$T>::MAX.midpoint(<$T>::MAX), <$T>::MAX);
        println!("{:?}", [$c::PI, $c::TAU, $c::GOLDEN_RATIO, $c::EULER_GAMMA, $c::FRAC_PI_2, $c::FRAC_PI_3, $c::FRAC_PI_4, $c::FRAC_PI_6, $c::FRAC_PI_8].map(<$T>::to_bits));
        println!("{:?}", [$c::FRAC_1_PI, $c::FRAC_2_PI, $c::FRAC_2_SQRT_PI, $c::SQRT_2, $c::FRAC_1_SQRT_2, $c::E, $c::LOG2_E, $c::LOG2_10].map(<$T>::to_bits));
        println!("{:?}", [$c::LOG10_E, $c::LOG10_2, $c::LN_2, $c::LN_10].map(<$T>::to_bits));
        println!("{:?} {:?}", [<$T>::RADIX, <$T>::MANTISSA_DIGITS, <$T>::DIGITS], [<$T>::MIN_EXP, <$T>::MAX_EXP, <$T>::MIN_10_EXP, <$T>::MAX_10_EXP]);
        println!("{:?} {:?}", [std::$T::RADIX, std::$T::MANTISSA_DIGITS, std::$T::DIGITS], [std::$T::MIN_EXP, std::$T::MAX_EXP, std::$T::MIN_10_EXP, std::$T::MAX_10_EXP]);
        println!("{:?}", [std::$T::MIN, std::$T::MAX, std::$T::MIN_POSITIVE, std::$T::EPSILON, std::$T::NAN, std::$T::INFINITY, std::$T::NEG_INFINITY].map(<$T>::to_bits));
    };
}

fn main() {
    show!(f64, double, [0.0, -0.0, 5e-324, -2.2250738585072014e-308, 2.0, f64::MAX, f64::NEG_INFINITY, f64::NAN]);
    show!(f32, single, [0.0, -0.0, 1e-45, -1.1754944e-38, 2.0, f32::MAX, f32::NEG_INFINITY, f32::NAN]);
    println!("{BYTES:?} {NEXT} {}", 0.0f64.classify() == FpCategory::Zero);
    println!("{} {} {}", 5.0f32.clamp(0.0, 1.0), (-5.0f32).clamp(0.0, 1.0), f32::NAN.clamp(0.0, 1.0));
    println!("{:?} {}", 1.5f32.to_be_bytes(), unsafe { (-2.5f64).to_int_unchecked::<i32>() });
    println!("{} {} {} {} {}", 7.0f64.algebraic_add(2.0), 7.0f64.algebraic_sub(2.0), 7.0f64.algebraic_mul(2.0), 7.0f32.algebraic_div(2.0), 7.0f32.algebraic_rem(2.0));
}
