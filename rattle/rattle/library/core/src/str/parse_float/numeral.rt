// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A number as it is written, with no sign.

use super::estimate::{Estimate, estimate};
use super::exact::exactly;
use super::format::Format;
use super::tie::break_tie;
use crate::intrinsics::wrapping_sub;

/// The digits of `whole` and `fraction` in a row, times `10^up / 10^down`.
#[derive(Clone, Copy)]
pub(super) struct Numeral<'a> {
    pub(super) whole: &'a [u8],
    pub(super) fraction: &'a [u8],
    /// An exponent stops growing at 2^66, which no count of digits can make up for.
    pub(super) up: u128,
    pub(super) down: u128,
    /// The first digits, as many as fit, and how many follow them.
    pub(super) leading: u64,
    pub(super) dropped: u128,
    ghost are_digits: { specs.decimal.AreDigits (whole.now ++ fraction.now) },
    ghost is_front: { specs.rounding.IsFront (specs.decimal.value_after 0 (whole.now ++ fraction.now)) leading dropped },
    ghost is_small: { (up ≤ 2 ^ 66) × (down ≤ 2 ^ 67) × (dropped ≤ 2 ^ 65) },
}

impl<'a> Numeral<'a> {
    #[inline]
    pub(super) fn read(text: &'a [u8]) -> Option<Numeral<'a>>
        ensures none { result ≡ None → specs.float_text.number text.now ≡ None }
        ensures some {
            (it : _) → result ≡ Some it → (n : specs.float_text.Number) × (specs.float_text.number text.now ≡ Some n)
                × (n.digits ≡ specs.decimal.value_after 0 (it.whole.now ++ it.fraction.now))
                × specs.rounding.AreCapped n.up n.down it.up it.down
        }
    {
        let (leading, whole_kept, whole_len) = read_digits(text, 0);
        let (whole, rest) = text.split_at(whole_len);
        let rest = without_point(rest);
        let (leading, fraction_kept, fraction_len) = read_digits(rest, leading);
        let (fraction, rest) = rest.split_at(fraction_len);
        if whole_len == 0 && fraction_len == 0 {
            return None;
        }

        let (up, down) = read_exponent(rest)?;
        let dropped = (whole_len - whole_kept) as u128 + (fraction_len - fraction_kept) as u128;
        Some(Numeral {
            whole,
            fraction,
            up,
            down: fraction_len as u128 + down,
            leading,
            dropped,
        })
    }

    /// The bits of the nearest float.
    #[inline]
    pub(super) fn nearest(self, format: Format) -> u64
        ensures {
            (up down : ℕ) → specs.rounding.AreCapped up down self.up self.down
                → specs.rounding.IsNearest format
                    (specs.decimal.value_after 0 (self.whole.now ++ self.fraction.now) * 10 ^ up) (10 ^ down) result
        }
    {
        // The leading digits are scaled by 10^(power - 342).
        let above = self.up + self.dropped + 342;
        if self.leading == 0 || above < self.down {
            return 0;
        }
        if above - self.down > 650 {
            return format.infinity();
        }
        let power = (above - self.down) as u64;

        if let Some(bits) = exactly(self.leading, power, format) {
            return bits;
        }
        match estimate(self.leading, (self.dropped > 0) as u64, power, format) {
            Estimate::Bits(bits) => bits,
            Estimate::NearTie {
                significand,
                exponent,
            } => break_tie(self, significand, exponent, format),
        }
    }
}

#[inline]
pub(super) fn split_sign(text: &[u8]) -> (bool, &[u8])
    ensures is_negative { result.0 ≡ specs.float_text.begins specs.decimal.minus text.now }
    ensures rest { result.1.now ≡ specs.float_text.without_sign text.now }
{
    if text.len() > 0 && text[0] == b'-' {
        return (true, text.split_at(1).1);
    }
    if text.len() > 0 && text[0] == b'+' {
        return (false, text.split_at(1).1);
    }
    (false, text)
}

#[inline]
fn without_point(text: &[u8]) -> &[u8]
    ensures { result.now ≡ specs.float_text.without_point text.now }
{
    if text.len() > 0 && text[0] == b'.' {
        text.split_at(1).1
    } else {
        text
    }
}

/// Appends the text's first digits to `leading` while it has room. It also gives how many it took, and how many
/// there are.
#[inline]
fn read_digits(text: &[u8], mut leading: u64) -> (u64, usize, usize)
    requires { leading < 10 ^ 19 }
    ensures value { result.0 ≡ specs.decimal.value_after leading (take result.1 text.now) }
    ensures fits { result.0 < 10 ^ 19 }
    ensures full { result.1 < result.2 → 10 ^ 18 ≤ result.0 }
    ensures no_room { 10 ^ 18 ≤ leading → result.1 ≡ 0 }
    ensures count { result.2 ≡ specs.float_text.digits_len text.now }
    ensures within { (result.1 ≤ result.2) × (result.2 ≤ length text.now) }
{
    let (len, mut index) = (text.len(), 0);
    'keeping: while index < len && leading < 1_000_000_000_000_000_000 {
        let digit = wrapping_sub(text[index], b'0');
        if digit > 9 {
            return (leading, index, index);
        }
        leading = leading * 10 + digit as u64;
        index += 1;
    }

    let kept = index;
    'dropping: while index < len && wrapping_sub(text[index], b'0') <= 9 {
        index += 1;
    }
    (leading, kept, index)
}

/// The powers of ten up and down.
#[inline]
fn read_exponent(text: &[u8]) -> Option<(u128, u128)>
    ensures none { result ≡ None → specs.float_text.exponent text.now ≡ None }
    ensures some {
        (up down : ℕ) → result ≡ Some (up, down) → (u : ℕ) × (d : ℕ) × (specs.float_text.exponent text.now ≡ Some (u, d))
            × (min u d ≡ 0) × (up ≡ min u (2 ^ 66)) × (down ≡ min d (2 ^ 66))
    }
{
    if text.len() == 0 {
        return Some((0, 0));
    }
    if text[0].to_ascii_lowercase() != b'e' {
        return None;
    }
    let (is_negative, digits) = split_sign(text.split_at(1).1);
    let size = read_capped(digits)?;
    Some(if is_negative { (0, size) } else { (size, 0) })
}

fn read_capped(digits: &[u8]) -> Option<u128>
    ensures none { result ≡ None → (length digits.now ≡ 0) ⊎ (specs.float_text.digits_len digits.now < length digits.now) }
    ensures some {
        (size : ℕ) → result ≡ Some size → (0 < length digits.now)
            × (specs.float_text.digits_len digits.now ≡ length digits.now)
            × (size ≡ min (specs.decimal.value_after 0 digits.now) (2 ^ 66))
    }
{
    if digits.len() == 0 {
        return None;
    }
    let (mut index, mut size) = (0, 0u128);
    while index < digits.len() {
        let digit = wrapping_sub(digits[index], b'0');
        if digit > 9 {
            return None;
        }
        size = size * 10 + digit as u128;
        if size > 0x4_0000_0000_0000_0000 {
            size = 0x4_0000_0000_0000_0000;
        }
        index += 1;
    }
    Some(size)
}
