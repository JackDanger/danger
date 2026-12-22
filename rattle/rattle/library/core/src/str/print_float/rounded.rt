// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A float's digits up to a given place. A tie goes to the even digit.

use super::scaled::scaled;
use super::{ONES, place_of};
use crate::marker::Model;
use crate::num::ten_to;
use crate::str::parse_float::natural::Natural;

/// No float has more digits than this, from its first to its last.
pub const MOST_DIGITS: usize = 767;

/// A finite float without its sign. A contract sees how many times `2^-1074` it is.
#[derive(Clone, Copy)]
pub struct Magnitude {
    significand: u64,
    twos: u64,
    ghost fits: { (significand < 2 ^ 53) × (twos < 2047) },
}

impl Model for Magnitude {
    ghost Value = { ℕ };

    ghost Magnitude = { λ significand twos. significand * 2 ^ twos };
}

impl Magnitude {
    #[inline]
    pub fn of(value: f64) -> Magnitude
        ensures { result ≡ specs.float_places.magnitude_of (specs.f64.to_bits value) }
    {
        let bits = value.to_bits();
        let (field, fraction) = (
            bits % 0x8000_0000_0000_0000 / 0x10_0000_0000_0000,
            bits % 0x10_0000_0000_0000,
        );
        if field == 0 {
            return Magnitude {
                significand: fraction,
                twos: 0,
            };
        }
        Magnitude {
            significand: 0x10_0000_0000_0000 + fraction,
            twos: field - 1,
        }
    }

    pub fn first_place(self) -> usize
        ensures { specs.float_places.IsFirstPlace self result }
    {
        if self.significand == 0 {
            return ONES;
        }
        let place = place_of(self.twos);
        let (whole, _) = scaled(4 * self.significand, self.twos, place);
        place - whole.ilog10() as usize
    }

    /// That place, or an earlier one after which it has only zeros.
    #[inline]
    pub fn needed_place(self, place: usize) -> usize
        ensures value { (result ≤ place) × (result < place → specs.float_places.EndsBy self result) }
        ensures room { specs.float_places.HasRoom self result }
        ensures bound { result ≤ 1383 }
    {
        // Each halving adds one digit.
        let last = if self.significand == 0 {
            ONES
        } else {
            ONES + 1074usize.saturating_sub(self.twos as usize)
        };
        if place <= last { place } else { last }
    }

    /// Its digits as a number. It may give up on more than 18, or on fewer for a subnormal float.
    pub fn rounded_word(self, place: usize) -> Option<u64>
        ensures { (digits : ℕ) → result ≡ Some digits → digits ≡ specs.float_places.rounded_at self place }
    {
        if self.significand == 0 {
            return Some(0);
        }
        let known = finest_place(self.twos);
        if place > known {
            return None;
        }
        let (halves, is_exact) = scaled(8 * self.significand, self.twos, known);
        if known - place > 19 {
            return Some(0);
        }
        let unit = ten_to((known - place) as u32);
        let kept = halves / unit;
        Some(halved(kept, is_exact & (kept * unit == halves)))
    }

    /// Writes its digits at the end of the buffer, and returns where they start.
    pub fn spell_rounded(self, place: usize, buffer: &mut [u8; MOST_DIGITS]) -> usize
        requires { specs.float_places.HasRoom self place }
        ensures fits { result < 767 }
        ensures spells { drop result buffer.new ≡ specs.decimal.of_natural (specs.float_places.rounded_at self place) }
    {
        // Whole limbs hold what is less than a half.
        let limbs = (1073 + 63u64).saturating_sub(self.twos) / 64;
        let mut number = Natural::of_word(
            self.significand,
            place.saturating_sub(ONES) as u64,
            self.twos + 64 * limbs - 1073,
        );
        let is_exact = number.drop_limbs(limbs as usize)
            & number.drop_digits(ONES.saturating_sub(place) as u64);
        spell_halved(&mut number, is_exact, buffer)
    }
}

/// The last place at which any significand's halves fit a word.
#[inline]
fn finest_place(twos: u64) -> usize
    requires { twos < 2047 }
    ensures { specs.float_steps.IsNearPlace twos result }
{
    // The table of powers ends at place 634.
    let place = place_of(twos);
    if place < 633 { place + 2 } else { place + 1 }
}

/// The whole number nearest to this many halves, or to a bit more if they aren't exact.
#[inline]
fn halved(halves: u64, is_exact: bool) -> u64
    ensures { result ≡ specs.float_places.halved halves is_exact }
{
    let is_even_tie = is_exact & (halves % 4 == 1);
    if is_even_tie {
        halves / 2
    } else {
        halves - halves / 2
    }
}

fn spell_halved(halves: &mut Natural, is_exact: bool, buffer: &mut [u8; MOST_DIGITS]) -> usize
    requires { specs.float_places.halved halves.old.value is_exact < 10 ^ 767 }
    ensures fits { result < 767 }
    ensures spells {
        drop result buffer.new ≡ specs.decimal.of_natural (specs.float_places.halved halves.old.value is_exact)
    }
{
    // Only the last two bits decide how it rounds.
    let last = halves.divide(4);
    halves.multiply_add(2, halved(last, is_exact));
    spell(halves, buffer)
}

fn spell(number: &mut Natural, buffer: &mut [u8; MOST_DIGITS]) -> usize
    requires { number.old.value < 10 ^ 767 }
    ensures fits { result < 767 }
    ensures spells { drop result buffer.new ≡ specs.decimal.of_natural number.old.value }
{
    // Of the digits that are still to be written, `group` has the last `count`.
    let (mut end, mut group, mut count) = (MOST_DIGITS, 0u64, 0u64);
    loop {
        if count == 0 {
            group = number.divide(10_000_000_000_000_000_000);
            count = 19;
        }
        buffer[end - 1] = b'0' + (group % 10) as u8;
        if group < 10 && number.is_zero() {
            return end - 1;
        }
        group /= 10;
        count -= 1;
        end -= 1;
    }
}
