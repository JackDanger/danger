// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How many digits of some place a number of quarter steps is worth.

use super::ONES;
use crate::cmp::Ordering;
use crate::num::ten_to;
use crate::str::parse_float::natural::Natural;
use crate::str::parse_float::powers::power_of_ten;

/// At this `twos` a quarter is 1.
const WHOLE: u64 = 1076;

/// The whole part of `quarters * 2^(twos - 1076) * 10^(place - 309)`, and whether that is all of it.
#[inline]
pub(super) fn scaled(quarters: u64, twos: u64, place: usize) -> (u64, bool)
    requires { (0 < quarters) × (quarters < 2 ^ 56) × specs.float_steps.IsNearPlace twos place }
    ensures value { specs.float_steps.IsScaled quarters twos place result.0 result.1 }
    ensures fits { result.0 < 2 ^ 64 - 1 }
{
    if place >= ONES && place - ONES <= 27 && twos + (place - ONES) as u64 <= WHOLE {
        return by_fives(quarters, twos, place - ONES);
    }
    if place <= ONES && ONES - place <= 19 && twos >= WHOLE && twos - WHOLE <= 8 {
        return by_division(quarters, twos - WHOLE, (ONES - place) as u64);
    }
    by_table(quarters, twos, place)
}

/// A ten is a five and a two, so this is exact in 128 bits.
#[inline]
fn by_fives(quarters: u64, twos: u64, places: usize) -> (u64, bool)
    requires {
        (quarters < 2 ^ 56) × (places ≤ 27) × (twos + places ≤ 1076)
            × specs.float_steps.IsNearPlace twos (309 + places)
    }
    ensures { specs.float_steps.IsScaled quarters twos (309 + places) result.0 result.1 }
{
    let product = quarters as u128 * FIVES[places] as u128;
    let down = WHOLE - twos - places as u64;
    let whole = product >> down;
    (whole as u64, whole << down == product)
}

#[inline]
fn by_division(quarters: u64, up: u64, zeros: u64) -> (u64, bool)
    requires { (quarters < 2 ^ 56) × (up ≤ 8) × (zeros ≤ 19) }
    ensures { specs.float_steps.IsScaled quarters (1076 + up) (309 - zeros) result.0 result.1 }
{
    let (number, unit) = (quarters << up, ten_to(zeros as u32));
    (number / unit, number % unit == 0)
}

/// The product with the power's first 128 bits is less than 2 of its last bit too low.
#[inline]
fn by_table(quarters: u64, twos: u64, place: usize) -> (u64, bool)
    requires { (0 < quarters) × (quarters < 2 ^ 56) × specs.float_steps.IsNearPlace twos place }
    ensures { specs.float_steps.IsScaled quarters twos place result.0 result.1 }
{
    let power = place as u64 + 33;
    let row = power_of_ten(power);
    let product = (row >> 64) * quarters as u128
        + (((row & 0xffff_ffff_ffff_ffff) * quarters as u128) >> 64);

    let down = 2278 - twos - ((power * 217_706 + 58_980) / 65_536 + 2);
    let whole = product >> down;
    let fraction = product - (whole << down);
    if fraction == 0 {
        return by_comparison(quarters, twos, place, whole as u64);
    }
    if fraction + 2 > 1 << down {
        return by_comparison(quarters, twos, place, whole as u64 + 1);
    }
    (whole as u64, false)
}

/// The number is less than 1 from `near`.
#[inline(never)]
fn by_comparison(quarters: u64, twos: u64, place: usize, near: u64) -> (u64, bool)
    requires {
        let value = quarters * specs.float_digits.scale twos place in
        (0 < quarters) × (twos < 2047) × (place ≤ 634)
            × (near * specs.float_digits.unit < value + specs.float_digits.unit)
            × (value < near * specs.float_digits.unit + specs.float_digits.unit)
    }
    ensures { specs.float_steps.IsScaled quarters twos place result.0 result.1 }
{
    // Neither side needs the tens that both have.
    let common = if place < ONES { place } else { ONES };
    let number = Natural::of_word(quarters, (place - common) as u64, twos);
    let whole = Natural::of_word(near, (ONES - common) as u64, WHOLE);
    match number.compare(&whole) {
        Ordering::Less => (near - 1, false),
        Ordering::Equal => (near, true),
        Ordering::Greater => (near, false),
    }
}

const FIVES: &[u64; 28] = &[
    1, 5, 25, 125, 625, 3_125, 15_625, 78_125, 390_625, 1_953_125, 9_765_625, 48_828_125,
    244_140_625, 1_220_703_125, 6_103_515_625, 30_517_578_125, 152_587_890_625, 762_939_453_125,
    3_814_697_265_625, 19_073_486_328_125, 95_367_431_640_625, 476_837_158_203_125,
    2_384_185_791_015_625, 11_920_928_955_078_125, 59_604_644_775_390_625, 298_023_223_876_953_125,
    1_490_116_119_384_765_625, 7_450_580_596_923_828_125,
];
