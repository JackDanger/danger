// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The exact comparison that settles a number which is close to halfway between two floats.

use super::format::Format;
use super::natural::Natural;
use super::numeral::Numeral;
use crate::cmp::Ordering;
use crate::num::ten_to;

/// The number is from `significand * 2^exponent` times the least float up to the next float.
#[inline(never)]
pub(super) fn break_tie(
    numeral: Numeral<'_>,
    significand: u64,
    exponent: u64,
    format: Format,
) -> u64
    requires few_zeros { numeral.up ≤ numeral.down + 400 }
    requires near {
        specs.rounding.IsJustAbove format
            (specs.decimal.value_after 0 (numeral.whole.now ++ numeral.fraction.now) * 10 ^ numeral.up)
            (10 ^ numeral.down) significand exponent
    }
    ensures {
        specs.rounding.IsNearest format
            (specs.decimal.value_after 0 (numeral.whole.now ++ numeral.fraction.now) * 10 ^ numeral.up)
            (10 ^ numeral.down) result
    }
{
    let half_unit = format.lowest() + 1;
    let (up, down) = if exponent > half_unit {
        (exponent - half_unit, 0)
    } else {
        (0, half_unit - exponent)
    };
    let halfway = Halfway {
        odd: 2 * significand + 1,
        up,
        down,
    };
    let (zeros, places) = (
        excess(numeral.up, numeral.down),
        excess(numeral.down, numeral.up),
    );

    // A power of ten has fewer than four bits for each zero.
    let is_small = numeral.dropped == 0
        && 4 * zeros + down as u128 <= 64
        && 4 * places + up as u128 <= 74;
    let order = if is_small {
        halfway.compare_small(numeral.leading, zeros as u64, places as u64)
    } else {
        halfway.compare_large(numeral.whole, numeral.fraction, zeros as u64, places)
    };

    let rounded = match order {
        Ordering::Less => significand,
        Ordering::Equal => significand + significand % 2,
        Ordering::Greater => significand + 1,
    };
    format.join(rounded, exponent)
}

/// The point between two floats, `odd * 2^up / 2^down`.
#[derive(Clone, Copy)]
struct Halfway {
    odd: u64,
    up: u64,
    down: u64,
    ghost is_small: { (odd < 2 ^ 54) × (up ≤ 1064) × (down ≤ 1075) },
}

impl Halfway {
    /// How `digits * 10^zeros / 10^places` compares with it, where both sides fit 128 bits.
    fn compare_small(self, digits: u64, zeros: u64, places: u64) -> Ordering
        requires { (4 * zeros + self.down ≤ 64) × (4 * places + self.up ≤ 74) }
        ensures {
            result ≡ specs.cmp.nat_cmp (digits * 10 ^ zeros * 2 ^ self.down) (self.odd * 10 ^ places * 2 ^ self.up)
        }
    {
        let number = (digits as u128 * ten_to(zeros as u32) as u128) << self.down;
        let halfway = (self.odd as u128 * ten_to(places as u32) as u128) << self.up;
        u128::cmp(&number, &halfway)
    }

    /// The same for any digits, if the number isn't far above it.
    fn compare_large(self, whole: &[u8], fraction: &[u8], zeros: u64, places: u128) -> Ordering
        requires are_digits { specs.decimal.AreDigits (whole.now ++ fraction.now) }
        requires one { min zeros places ≡ 0 }
        requires near {
            specs.decimal.value_after 0 (whole.now ++ fraction.now) * 10 ^ zeros * 2 ^ self.down
                < (self.odd + 1) * 10 ^ places * 2 ^ self.up
        }
        ensures {
            result ≡ specs.cmp.nat_cmp
                (specs.decimal.value_after 0 (whole.now ++ fraction.now) * 10 ^ zeros * 2 ^ self.down)
                (self.odd * 10 ^ places * 2 ^ self.up)
        }
    {
        // The point has at most `down` places, so later digits only say whether the number is past it.
        let cut = excess(places, self.down as u128);
        let (whole, fraction, has_more) = cut_off(whole, fraction, cut);
        let number = Natural::of_digits(whole, fraction, zeros, self.down);
        let halfway = Natural::of_word(self.odd, (places - cut) as u64, self.up);
        match number.compare(&halfway) {
            Ordering::Less => Ordering::Less,
            Ordering::Equal => if has_more {
                Ordering::Greater
            } else {
                Ordering::Equal
            },
            Ordering::Greater => Ordering::Greater,
        }
    }
}

/// Cuts off the last `count` digits, and says whether any of them is above 0.
fn cut_off<'a>(whole: &'a [u8], fraction: &'a [u8], count: u128) -> (&'a [u8], &'a [u8], bool)
    requires { specs.decimal.AreDigits (whole.now ++ fraction.now) }
    ensures are_digits { specs.decimal.AreDigits (result.0.now ++ result.1.now) }
    ensures value {
        (rest : ℕ) × (rest < 10 ^ count) × (result.2 ≡ ltb 0 rest)
            × (specs.decimal.value_after 0 (whole.now ++ fraction.now)
                ≡ specs.decimal.value_after 0 (result.0.now ++ result.1.now) * 10 ^ count + rest)
    }
{
    let (fraction, fraction_cut) = split_last(fraction, count);
    let (whole, whole_cut) = split_last(whole, count - fraction_cut.len() as u128);
    (
        whole,
        fraction,
        !(are_zeros(whole_cut) & are_zeros(fraction_cut)),
    )
}

fn excess(number: u128, other: u128) -> u128
    ensures { result ≡ number - other }
{
    if number > other { number - other } else { 0 }
}

/// Splits off the last `count` digits, or all if there are fewer.
fn split_last(digits: &[u8], count: u128) -> (&[u8], &[u8])
    ensures front { result.0.now ≡ take (length digits.now - count) digits.now }
    ensures back { result.1.now ≡ drop (length digits.now - count) digits.now }
{
    digits.split_at(excess(digits.len() as u128, count) as usize)
}

fn are_zeros(digits: &[u8]) -> bool
    requires { specs.decimal.AreDigits digits.now }
    ensures { result ≡ eqb (specs.decimal.value_after 0 digits.now) 0 }
{
    let mut index = 0;
    while index < digits.len() {
        if digits[index] != b'0' {
            return false;
        }
        index += 1;
    }
    true
}
