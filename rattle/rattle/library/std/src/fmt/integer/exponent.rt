// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `{:e}` and `{:E}` for integers.

use super::wide::spell_decimal;
use crate::fmt::{Formatter, LowerExp, Result, UpperExp};
use crate::string::String;
use crate::third_party::digits::decimal::ROOM;
use core::str;

macro_rules! with_exponent {
    ($($unsigned:ident $signed:ident),*) => {
        with_exponent!(LowerExp "e": $($unsigned $signed),*);
        with_exponent!(UpperExp "E": $($unsigned $signed),*);
    };
    ($name:ident $marker:literal: $($unsigned:ident $signed:ident),*) => {$(
        impl $name for $unsigned {
            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                show(f, true, *self as u128, $marker)
            }
        }

        impl $name for $signed {
            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                show(f, *self >= 0, self.unsigned_abs() as u128, $marker)
            }
        }
    )*};
}

with_exponent!(u8 i8, u16 i16, u32 i32, u64 i64, usize isize, u128 i128);

fn show(f: &mut Formatter<'_>, is_nonnegative: bool, magnitude: u128, marker: &str) -> Result {
    let (kept, dropped) = match f.precision() {
        Some(places) => rounded(magnitude, places),
        None => without_zeros(magnitude),
    };
    let mut buffer = [0; ROOM];
    let digits = spelled(&mut buffer, kept);
    let mut text = significand(digits, f.precision());
    text.push_str(marker);
    let exponent = (dropped + digits.len() - 1) as u8;
    if exponent >= 10 {
        text.push((b'0' + exponent / 10) as char);
    }
    text.push((b'0' + exponent % 10) as char);

    let sign = f.sign(is_nonnegative);
    f.pad_number(sign, "", text.as_str())
}

/// The digits with a point after the first. A precision cuts them short, or adds zeros.
pub(crate) fn significand(digits: &[u8], precision: Option<usize>) -> String
    requires { 0 < length digits.now × specs.decimal.AreDigits digits.now }
{
    let (first, rest) = digits.split_at(1);
    let places = precision.unwrap_or(rest.len());
    let mut text = String::with_capacity(ROOM);
    push_digits(&mut text, first);
    if places > 0 {
        text.push('.');
    }

    // A carry gives one digit more, which is a zero.
    let shown = if places < rest.len() {
        places
    } else {
        rest.len()
    };
    push_digits(&mut text, rest.split_at(shown).0);
    push_zeros(&mut text, places - shown);
    text
}

fn spelled(buffer: &mut [u8; ROOM], number: u128) -> &[u8]
    ensures digits { result.now ≡ specs.decimal.of_natural number }
    ensures length { 0 < length result.now × length result.now ≤ 48 }
{
    let start = spell_decimal(buffer, number);
    let whole: &[u8] = buffer;
    whole.split_at(start).1
}

pub(crate) fn push_digits(text: &mut String, digits: &[u8])
    requires { specs.decimal.AreDigits digits.now }
    ensures { text.new ≡ text.old ++ digits.now }
{
    text.push_str(unsafe { str::from_utf8_unchecked(digits) });
}

pub(crate) fn push_zeros(text: &mut String, mut count: usize)
    ensures { text.new ≡ text.old ++ specs.str.repeated count [ specs.decimal.digit 0 ] }
{
    while count > 0 {
        text.push('0');
        count -= 1;
    }
}

/// Without the zeros at its end, and how many there were.
fn without_zeros(number: u128) -> (u128, usize)
    ensures same { result.0 * 10 ^ result.1 ≡ number }
    ensures all { (number ≡ 0) ⊎ ¬ (result.0 % 10 ≡ 0) }
    ensures few { result.1 ≤ 38 }
{
    let (mut kept, mut dropped) = (number, 0);
    while kept > 0 && kept % 10 == 0 {
        kept /= 10;
        dropped += 1;
    }
    (kept, dropped)
}

/// Rounds to this many digits after the first, and says how many went. A tie goes to the even digit.
fn rounded(number: u128, places: usize) -> (u128, usize)
    ensures rounds { specs.exponents.IsRounded number places result.0 result.1 }
    ensures few { result.1 ≤ 38 }
{
    // The digits in front of those that are kept show how many are too many.
    let (mut front, mut left) = (number / 10, places);
    while front > 0 && left > 0 {
        front /= 10;
        left -= 1;
    }
    let (mut unit, mut dropped) = (1, 0);
    while front > 0 {
        front /= 10;
        unit *= 10;
        dropped += 1;
    }

    let (kept, rest) = (number / unit, number % unit);
    let goes_up = rest > unit - rest || (rest == unit - rest && kept % 2 == 1);
    (if goes_up { kept + 1 } else { kept }, dropped)
}
