// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Showing floats. `core` finds the digits, and this lays them out.

pub(super) mod plain;

use crate::fmt::integer::exponent::{push_digits, push_zeros, significand};
use crate::fmt::{Formatter, Result, Write};
use crate::string::String;
use crate::third_party::digits::decimal::{self, ROOM};
use core::str::print_float::{MOST_DIGITS, Magnitude, ONES, f32_digits, f64_digits};

pub(super) fn show_f32<W: Write>(f: &mut Formatter<'_, W>, value: f32) -> Result
    ensures {
        specs.fmt.Writes W-Write.written W-Write.failed
          (specs.float_digits.text specs.float_digits.binary32 (specs.bits.of_f32 value)) f.old f.new result
    }
{
    if f.is_plain() {
        plain::show_f32(f, value)
    } else {
        Float::Single(value).show(f, Notation::Point)
    }
}

pub(super) fn show_f64<W: Write>(f: &mut Formatter<'_, W>, value: f64) -> Result
    ensures {
        specs.fmt.Writes W-Write.written W-Write.failed
          (specs.float_digits.text specs.float_digits.binary64 (specs.f64.to_bits value)) f.old f.new result
    }
{
    if f.is_plain() {
        plain::show_f64(f, value)
    } else {
        Float::Double(value).show(f, Notation::Point)
    }
}

#[derive(Clone, Copy)]
pub(super) enum Float {
    Single(f32),
    Double(f64),
}

impl Float {
    pub(super) fn show<W: Write>(self, f: &mut Formatter<'_, W>, notation: Notation) -> Result
        ensures { specs.fmt.WritesSome W-Write.written W-Write.failed (λ _. ⊤) f.old f.new result }
    {
        let value = self.widened();
        let sign = f.sign(value.is_sign_positive());
        if !value.is_finite() {
            return if value.is_nan() {
                f.pad_number("", "", "NaN")
            } else {
                f.pad_number(sign, "", "inf")
            };
        }

        let text = match f.precision() {
            Some(places) => notation.of_rounded(Magnitude::of(value), places),
            None => self.shortest(notation),
        };
        f.pad_number(sign, "", text.as_str())
    }

    #[inline]
    fn widened(self) -> f64 {
        match self {
            Float::Single(value) => f64::from(value),
            Float::Double(value) => value,
        }
    }

    /// It has the fewest digits that are read back as this float.
    fn shortest(self, notation: Notation) -> String {
        let found = match self {
            Float::Single(value) => f32_digits(value),
            Float::Double(value) => f64_digits(value),
        };
        let (word, place) = found.unwrap_or((0, ONES));
        notation.of_digits(spelled(&mut [0; ROOM], word), place, None)
    }
}

#[derive(Clone, Copy)]
pub(super) enum Notation {
    Point,
    /// The character stands before the exponent.
    Exponent(char),
    /// With no precision, it has an exponent below 1e-4 and from 1e16 up, and otherwise a point.
    Debug,
}

impl Notation {
    fn of_rounded(self, magnitude: Magnitude, places: usize) -> String {
        let before_point = if let Notation::Exponent(_) = self {
            magnitude.first_place()
        } else {
            ONES
        };
        let place = magnitude.needed_place(before_point.saturating_add(places));
        if let Some(word) = magnitude.rounded_word(place) {
            return self.of_digits(spelled(&mut [0; ROOM], word), place, Some(places));
        }

        let mut buffer = [0; MOST_DIGITS];
        let start = magnitude.spell_rounded(place, &mut buffer);
        self.of_digits(buffer.as_slice().split_at(start).1, place, Some(places))
    }

    /// The last digit is at this place.
    fn of_digits(self, digits: &[u8], place: usize, precision: Option<usize>) -> String
        requires digits { specs.decimal.AreDigits digits.now }
        requires bounds { (0 < length digits.now) × (length digits.now ≤ 767) × (place ≤ 1383) }
    {
        let exponent = (ONES + digits.len() - 1) as i32 - place as i32;
        let marker = match (self, precision) {
            (Notation::Exponent(marker), _) => marker,
            (Notation::Debug, None) if exponent < -4 || exponent >= 16 => 'e',
            (Notation::Debug, None) => return with_point(digits, place, 1),
            _ => return with_point(digits, place, precision.unwrap_or(0)),
        };
        with_exponent(significand(digits, precision), marker, exponent)
    }
}

/// It has at least `least_places` digits after the point.
fn with_point(digits: &[u8], place: usize, least_places: usize) -> String
    requires { specs.decimal.AreDigits digits.now }
{
    let places = place.saturating_sub(ONES);
    let (whole, fraction) = digits.split_at(digits.len().saturating_sub(places));
    let mut text = String::with_capacity(ROOM);
    if whole.is_empty() {
        text.push('0');
    } else {
        push_digits(&mut text, whole);
        push_zeros(&mut text, ONES.saturating_sub(place));
    }

    if places > 0 || least_places > 0 {
        text.push('.');
        push_zeros(&mut text, places - fraction.len());
        push_digits(&mut text, fraction);
        push_zeros(&mut text, least_places.saturating_sub(places));
    }
    text
}

fn with_exponent(mut text: String, marker: char, exponent: i32) -> String {
    text.push(marker);
    if exponent < 0 {
        text.push('-');
    }
    push_digits(
        &mut text,
        spelled(&mut [0; ROOM], exponent.unsigned_abs() as u64),
    );
    text
}

#[inline]
fn spelled(buffer: &mut [u8; ROOM], word: u64) -> &[u8]
    ensures digits { specs.decimal.AreDigits result.now }
    ensures length { 0 < length result.now × length result.now ≤ 48 }
{
    let start = decimal::spell(buffer, ROOM, word);
    let whole: &[u8] = buffer;
    whole.split_at(start).1
}
