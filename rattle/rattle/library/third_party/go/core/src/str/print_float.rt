// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.
// Modified by Anthropic, 2026-12-14

//! The fewest decimal digits that are read back as a float, or those up to a given place. It is public only for `fmt`.
//!
//! The first is adapted from the earlier Rattle's core.

mod rounded;
mod scaled;

pub use rounded::{MOST_DIGITS, Magnitude};
use scaled::scaled;

/// The place of the ones. A digit at place `p` counts `10^(ONES - p)`.
pub const ONES: usize = 309;

/// The digits as a number and the place of the last, if it is finite. The sign is left out.
pub fn f32_digits(value: f32) -> Option<(u64, usize)>
    ensures value {
        result ≡ specs.float_digits.digits_of specs.float_digits.binary32 (specs.bits.of_f32 value)
    }
    ensures bounds { elim result [ Some it ↦ specs.float_steps.AreInRange it.0 it.1 | None ↦ ⊤ ] }
{
    let bits = value.to_bits();
    let (field, fraction) = (bits % 0x8000_0000 / 0x80_0000, bits % 0x80_0000);
    if field == 0xff {
        return None;
    }
    Some(of_fields(field as u64, fraction as u64, 0x80_0000, 925))
}

pub fn f64_digits(value: f64) -> Option<(u64, usize)>
    ensures value {
        result ≡ specs.float_digits.digits_of specs.float_digits.binary64 (specs.f64.to_bits value)
    }
    ensures bounds { elim result [ Some it ↦ specs.float_steps.AreInRange it.0 it.1 | None ↦ ⊤ ] }
{
    let bits = value.to_bits();
    let (field, fraction) = (
        bits % 0x8000_0000_0000_0000 / 0x10_0000_0000_0000,
        bits % 0x10_0000_0000_0000,
    );
    if field == 0x7ff {
        return None;
    }
    Some(of_fields(field, fraction, 0x10_0000_0000_0000, 0))
}

/// The format's least step is `2^lift / 2^1074`.
#[inline]
fn of_fields(field: u64, fraction: u64, hidden: u64, lift: u64) -> (u64, usize)
    requires { (fraction < hidden) × (hidden ≤ 2 ^ 52) × (field + lift < 2047) }
    ensures value {
        result ≡ specs.float_digits.shortest (cond (eqb field 0) fraction (hidden + fraction))
            (eqb fraction 0 && ltb 1 field) (field - 1 + lift)
    }
    ensures bounds { specs.float_steps.AreInRange result.0 result.1 }
{
    if field > 0 {
        shortest(
            hidden + fraction,
            (fraction == 0) & (field > 1),
            field - 1 + lift,
        )
    } else if fraction > 0 {
        shortest(fraction, false, lift)
    } else {
        (0, ONES)
    }
}

/// The float is `significand * 2^twos / 2^1074`. If it is narrow, the one below is half as far as the one above.
fn shortest(significand: u64, is_narrow: bool, twos: u64) -> (u64, usize)
    requires { (0 < significand) × (significand < 2 ^ 53) × (twos < 2047) }
    ensures value { result ≡ specs.float_digits.shortest significand is_narrow twos }
    ensures bounds { specs.float_steps.AreInRange result.0 result.1 }
{
    // The step to the next float is from 1 to 10 digits of this place, so at most one multiple of ten is near.
    let place = place_of(twos);
    let (least, most) = ends(significand, is_narrow, twos, place);
    let tens = most / 10 * 10;
    if least <= tens {
        return without_zeros(tens, place);
    }
    if least <= most {
        return (nearest(significand, twos, place, least, most), place);
    }

    // Only a narrow float gets here.
    let (least, most) = ends(significand, is_narrow, twos, place + 1);
    (
        nearest(significand, twos, place + 1, least, most),
        place + 1,
    )
}

/// The place of the first digit of `2^twos / 2^1074`. 78913 / 2^18 is about log10(2).
#[inline]
fn place_of(twos: u64) -> usize
    requires { twos < 2047 }
    ensures { specs.float_steps.IsPlaceOf twos result }
{
    633 - ((twos * 78_913 + 182_094) >> 18) as usize
}

/// The least and the greatest number with its last digit at this place that is read as the float.
#[inline]
fn ends(significand: u64, is_narrow: bool, twos: u64, place: usize) -> (u64, u64)
    requires { (0 < significand) × (significand < 2 ^ 53) × specs.float_steps.IsNearPlace twos place }
    ensures least { result.0 ≡ specs.float_digits.least_at significand is_narrow twos place }
    ensures most { result.1 ≡ specs.float_digits.most_at significand is_narrow twos place }
{
    let is_even = significand % 2 == 0;
    let (below, is_whole) = scaled(4 * significand - if is_narrow { 1 } else { 2 }, twos, place);
    let least = if is_whole & is_even { below } else { below + 1 };
    let (above, is_whole) = scaled(4 * significand + 2, twos, place);
    (
        least,
        if is_whole & !is_even {
            above - 1
        } else {
            above
        },
    )
}

#[inline]
fn nearest(significand: u64, twos: u64, place: usize, least: u64, most: u64) -> u64
    requires { (0 < significand) × (significand < 2 ^ 53) × specs.float_steps.IsNearPlace twos place }
    ensures {
        result ≡ max least (min most
            ((8 * significand * specs.float_digits.scale twos place + specs.float_digits.unit)
                / (2 * specs.float_digits.unit)))
    }
{
    let (twice, _) = scaled(8 * significand, twos, place);
    let rounded = (twice + 1) / 2;
    let capped = if rounded < most { rounded } else { most };
    if capped < least { least } else { capped }
}

fn without_zeros(digits: u64, place: usize) -> (u64, usize)
    ensures place { result.1 ≤ place }
    ensures value { result.0 * 10 ^ (place - result.1) ≡ digits }
    ensures all { 0 < result.1 → 0 < result.0 % 10 }
{
    let (mut kept, mut last) = (digits, place);
    while last > 0 && kept % 10 == 0 {
        kept /= 10;
        last -= 1;
    }
    (kept, last)
}
