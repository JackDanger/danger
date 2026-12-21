// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The methods of numbers, at the ends of their ranges.

#![dialect(Rust)]

use core::num::IntErrorKind::{self, Empty, InvalidDigit, NegOverflow, PosOverflow};

fn checks() -> bool {
    200u8.checked_add(55).unwrap_or(0) == 255
        && 200u8.checked_add(56).is_none()
        && (-128i8).checked_sub(1).is_none()
        && 0x1_0000_0000u64.checked_mul(0x1_0000_0000).is_none()
        && (-64i8).checked_mul(2).unwrap_or(0) == -128
        && (-128i8).checked_div(-1).is_none()
        && (-7i32).checked_rem(2).unwrap_or(0) == -1
        && 7usize.checked_div(0).is_none()
}

fn saturates() -> bool {
    250u8.saturating_add(10) == 255
        && 3usize.saturating_sub(4) == 0
        && 100i8.saturating_mul(-2) == -128
        && 1i16.saturating_sub(-32768) == 32767
}

fn rounds_up() -> bool {
    7u32.div_ceil(2) == 4
        && 9u64.next_multiple_of(8) == 16
        && 129u8.checked_next_power_of_two().is_none()
        && 0usize.checked_next_power_of_two().unwrap_or(0) == 1
}

fn raises() -> bool {
    (-2i8).pow(7) == -128 && 3u64.pow(40) == 12_157_665_459_056_928_801 && 2.0f64.powi(-2) == 0.25
}

fn moves_bits() -> bool {
    0u32.leading_zeros() == 32
        && 0u64.trailing_zeros() == 64
        && 0xf0f1u16.count_ones() == 9
        && 0x81u8.rotate_left(9) == 3
        && 1u64.rotate_right(64) == 1
        && u32::from_le_bytes(0x0403_0201u32.to_le_bytes()) == u32::from_le_bytes([1, 2, 3, 4])
}

fn rounds() -> bool {
    2.5f64.round() == 3.0
        && 2.5f64.round_ties_even() == 2.0
        && (-0.5f32).floor() == -1.0
        && 0.1f64.mul_add(10.0, -1.0) > 0.0
        && f64::NAN.max(1.0) == 1.0
}

fn converts() -> bool {
    u8::try_from(256u64).is_err() && u64::try_from(-1i64).is_err() && i64::from(-1i8) == -1 && f64::from(3u32) == 3.0
}

fn limits() -> bool {
    i8::MIN.signum() == -1
        && (-7i64).rem_euclid(-3) == 2
        && (-1i32).rem_euclid(i32::MIN) == i32::MAX
        && 2.0f64.clamp(0.0, 1.0) == 1.0
        && f64::NAN.clamp(0.0, 1.0).is_nan()
}

fn fails(text: &str, unsigned: IntErrorKind, signed: IntErrorKind) -> bool {
    matches!(text.parse::<u128>(), Err(it) if *it.kind() == unsigned)
        && matches!(text.parse::<i128>(), Err(it) if *it.kind() == signed)
}

fn parses_128_bits() -> bool {
    "340282366920938463463374607431768211455".parse::<u128>().ok() == Some(u128::MAX)
        && "+0000170141183460469231731687303715884105727".parse::<i128>().ok() == Some(i128::MAX)
        && "-170141183460469231731687303715884105728".parse::<i128>().ok() == Some(i128::MIN)
        && "170141183460469231731687303715884105728".parse::<i128>().is_err()
        && "-0".parse::<i128>().ok() == Some(0)
        && "18446744073709551616".parse::<u64>().is_err()
        && fails("340282366920938463463374607431768211456", PosOverflow, PosOverflow)
        && fails("3402823669209384634633746074317682114550", PosOverflow, PosOverflow)
        && fails("-170141183460469231731687303715884105729", InvalidDigit, NegOverflow)
        && fails("34028236692093846346337460743176821145x", InvalidDigit, InvalidDigit)
        && fails("-", InvalidDigit, InvalidDigit)
        && fails("", Empty, Empty)
}

fn casts(float: f64, unsigned: u128, signed: i128) -> bool {
    float as u128 == unsigned && float as i128 == signed
}

fn casts_to_128_bits() -> bool {
    // 2 ^ 127 and 2 ^ 128, and the floats on either side of them.
    let (half, whole) = (0x47e0_0000_0000_0000, 0x47f0_0000_0000_0000);
    casts(f64::NAN, 0, 0)
        && casts(f64::INFINITY, u128::MAX, i128::MAX)
        && casts(f64::NEG_INFINITY, 0, i128::MIN)
        && casts(-0.99, 0, 0)
        && casts(-1.5, 0, -1)
        && casts(-18446744073709555712.0, 0, -0x1_0000_0000_0000_1000)
        && casts(f64::from_bits(half - 1), (1 << 127) - (1 << 74), i128::MAX - ((1 << 74) - 1))
        && casts(-f64::from_bits(half - 1), 0, i128::MIN + (1 << 74))
        && casts(f64::from_bits(half), 1 << 127, i128::MAX)
        && casts(-f64::from_bits(half), 0, i128::MIN)
        && casts(-f64::from_bits(half + 1), 0, i128::MIN)
        && casts(f64::from_bits(whole - 1), u128::MAX - ((1 << 75) - 1), i128::MAX)
        && casts(f64::from_bits(whole), u128::MAX, i128::MAX)
        && f32::MAX as u128 == 0xffff_ff00 << 96
        && f32::MIN as i128 == i128::MIN
        && f32::NAN as i128 == 0
}

fn shifts_by_128_bits(small: u128, large: i128) -> bool {
    let mut byte = 1u8;
    byte <<= small;
    byte == 128 && -128i8 >> &small == -1 && 1u128 << large == 1 << 127u128 && i128::MIN >> large == -1
}

fn casts_floats(nan: f64, large: f32) -> bool {
    nan as i64 == 0
        && large as u64 == u64::MAX
        && -large as i8 == -128
        && -large as usize == 0
        && 255.9 as u8 == 255
        && -0.9f32 as i32 == 0
        && nan.min(1.0) == 1.0
        && large.max(nan as f32).copysign(-0.0) == -large
}

const NONE: i32 = f64::NAN as i32;
const MOST: u128 = f32::INFINITY as u128;
const ENDS: [i8; 4] = [-128.9 as i8, -129.0 as i8, 127.9f32 as i8, 128.0 as i8];
const WORDS: [isize; 2] = [-1.0 as usize as isize, f64::NEG_INFINITY as isize];
const NARROW: [f32; 3] = [0.1f64 as f32, 1e39f64 as f32, -1e-46f64 as f32];
static EXACT: f64 = 0.1f32 as f64;
static ROW: [u8; 2.9 as usize] = [255.9 as u8, (0.5 + 255.5) as u8];

fn casts_in_constants() -> bool {
    NONE == 0
        && MOST == u128::MAX
        && ENDS == [-128, -128, 127, 127]
        && WORDS == [0, isize::MIN]
        && NARROW[0] == 0.1
        && NARROW[1] == f32::INFINITY
        && NARROW[2].to_bits() == 0x8000_0000
        && EXACT.to_bits() == 0x3fb9_9999_a000_0000
        && ROW == [255, 255]
}

fn main() -> u8 {
    let holds = checks() && saturates() && rounds_up() && raises() && moves_bits() && rounds() && converts();
    let wide = parses_128_bits() && casts_to_128_bits() && shifts_by_128_bits(7, 127) && casts_in_constants();
    if holds && limits() && wide && casts_floats(f64::NAN, 1e30) { 0 } else { 1 }
}
