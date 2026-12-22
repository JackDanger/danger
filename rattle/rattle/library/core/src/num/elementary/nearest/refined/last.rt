// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The last stages, which no known argument needs. Each has so many limbs that it is proved to decide.
//!
//! They work in place, since the copies that a `Fraction` makes would overflow the stack.

use super::fraction::mul_add;
use crate::num::elementary::nearest::limbs::{add, divide, multiply};
use crate::num::elementary::nearest::marks::{ONE, digits_and_twos};
use crate::num::elementary::nearest::series::Series;
use crate::num::elementary::nearest::unwind;

/// Exponents have 116 places here.
const WHOLE: u128 = 0x10_0000_0000_0000_0000_0000_0000_0000;

/// Whether `sinh(t)` or `cosh(t)` is above the value.
pub(super) fn hyperbolic(is_cosh: bool, t: u64, value: u64) -> bool
    requires { specs.marks.IsExponent t × specs.marks.IsPositive value }
    ensures { specs.marks.Exceeds result (specs.comparisons.hyperbolic is_cosh t) value }
{
    let series = if is_cosh { Series::Cosh } else { Series::Sinh };
    unwind::exceeds_at_last::<250_000>(t, (series, ONE), (Series::One, value))
}

/// Whether that power of 2 or 10 is above the value. It is `None` if the exponent is whole.
pub(super) fn power(is_ten: bool, is_negative: bool, exponent: u64, value: u64) -> Option<bool>
    requires { specs.last_stages.IsModest exponent × specs.marks.IsPositive value }
    ensures { specs.last_stages.PowerExceeds is_ten is_negative exponent value result }
{
    let size = in_places(exponent);
    if size % WHOLE == 0 {
        return None;
    }
    let lack = if is_negative {
        1100 * WHOLE + size
    } else {
        1100 * WHOLE - size
    };
    if is_ten {
        return Some(stays_below_one::<90_000>(10, lack, value));
    }
    Some(stays_below_one::<12_000>(2, lack, value))
}

fn in_places(mark: u64) -> u128
    requires { specs.last_stages.IsModest mark }
    ensures { specs.last_stages.IsInPlaces mark result × (result ≤ 1100 * 2 ^ 116) }
{
    let (digits, twos) = digits_and_twos(mark);
    ((digits as u128) << twos - 958) / 2
}

/// Whether `value * base^(exponent - 1100)` is below 1.
///
/// Its square is too, if it is. Squaring doubles the exponent, so each of that one's places becomes whole in turn.
#[inline(never)]
fn stays_below_one<const N: usize>(base: u64, exponent: u128, value: u64) -> bool
    requires given { specs.last_stages.IsGiven N base exponent value }
    requires apart { specs.last_stages.IsApart N (specs.last_stages.shortfall base exponent value) }
    ensures { specs.series.HasSign result (specs.last_stages.shortfall base exponent value) }
{
    let (digits, twos) = digits_and_twos(value);
    let mut limbs = [0; N];
    add(&mut limbs, digits, 64 * N as u64 + twos - 2175);
    let mut count: u64 = 0;
    while count < 1100 {
        divide(&mut limbs, base / 2);
        count += 1;
    }

    let (mut rest, mut whole) = (exponent, WHOLE);
    while rest > 0 {
        if rest < whole {
            square::<N>(&mut limbs);
            whole /= 2;
            continue;
        }
        if !multiply(&mut limbs, base) {
            return false;
        }
        rest -= whole;
    }
    true
}

fn square<const N: usize>(limbs: &mut [u64])
    requires { specs.limbs.AreLimbs limbs.old × (length limbs.old ≡ N) × (0 < N) }
    ensures { specs.limbs.AreLimbs limbs.new × specs.fractions.Multiplies N limbs.old limbs.old limbs.new }
{
    let mut sum = [0; N];
    let mut index = 0;
    while index < N {
        add_row(&mut sum, limbs, limbs[index]);
        index += 1;
    }
    limbs.copy_from_slice(&sum);
}

/// It follows its namesake in `fraction.rt`.
fn add_row(sum: &mut [u64], row: &[u64], factor: u64)
    requires { specs.limbs.AreLimbs sum.old × (length sum.old ≡ length row.now) × (0 < length row.now) }
    ensures { specs.limbs.AreLimbs sum.new × specs.fractions.AddsRow row.now sum.old factor sum.new }
{
    let (mut carry, mut index) = (mul_add(row[0], factor, sum[0], 0).1, 0);
    while index + 1 < row.len() {
        let (low, high) = mul_add(row[index + 1], factor, sum[index + 1], carry);
        sum[index] = low;
        carry = high;
        index += 1;
    }
    sum[index] = carry;
}
