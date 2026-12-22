// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compares an exponential with a number, unless they agree in about 100 bits.

use super::marks::digits_and_twos;
use crate::num::long::carrying_mul_add_u128;

/// With 116 places after the point.
const LN_2: u128 = 0xb_1721_7f7d_1cf7_9abc_9e3b_3980_3f2f;

/// 2^126 / 26!
const LAST_TERM: u128 = 210940721364;

/// `LAST_TERM * 26!`, which stands for 1.
const UNIT: u128 = 0x3fff_ffff_ff33_cd94_ccee_945c_7e00_0000;

const ERROR: u128 = 0x100_0000;

/// The number comes as digits and twos, like a mark's.
pub(super) fn exp_exceeds(is_negative: bool, exponent: u64, number: (u128, u64)) -> Option<bool>
    requires { specs.marks.IsExponent exponent × (number.1 < 2048) }
    ensures { specs.marks.MayExceed result (specs.marks.power is_negative exponent) (specs.marks.dyadic number) }
{
    // The exponential is 2^(doublings - 1100) * e^rest.
    let (digits, twos) = digits_and_twos(exponent);
    let size = digits as u128 * (1 << twos - 959);
    let moved = if is_negative {
        1100 * LN_2 - size
    } else {
        1100 * LN_2 + size
    };
    let (doublings, rest) = ((moved / LN_2) as u64, moved % LN_2);

    // The number over that power of two, with 126 places, fits if it is anywhere near.
    let (digits, twos) = number;
    if twos + 151 < doublings || twos + 23 >= doublings {
        return None;
    }
    let (goal, over) = carrying_mul_add_u128(digits, 1 << twos + 151 - doublings, 0, 0);
    if over > 0 {
        return None;
    }

    let (power, goal) = (series(rest * 4096), high_product(goal, 4 * UNIT));
    if power.saturating_sub(goal) > ERROR {
        return Some(true);
    }
    if goal.saturating_sub(power) > ERROR {
        return Some(false);
    }
    None
}

/// `UNIT * e^x`, by 27 terms, where `x` has 128 places.
fn series(x: u128) -> u128
    requires { 10 * x ≤ 7 * 2 ^ 128 }
    ensures { specs.marks.IsSummed 85070591729987756902836667416576000000 x result }
{
    let (mut sum, mut term, mut left): (u128, u128, u64) = (LAST_TERM, LAST_TERM, 26);
    while left > 0 {
        term *= left as u128;
        sum = term + high_product(sum, x);
        left -= 1;
    }
    sum
}

fn high_product(a: u128, b: u128) -> u128
    ensures { result ≡ a * b / 2 ^ 128 }
{
    carrying_mul_add_u128(a, b, 0, 0).1
}
