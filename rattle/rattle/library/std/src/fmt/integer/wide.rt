// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The same for 128 bits.

use super::Radix;
use crate::fmt::{Formatter, Result, Write};
use crate::third_party::digits::decimal::{self, ROOM};
use core::str;

const HALF: u128 = 0x1_0000_0000_0000_0000;
const QUARTER: u64 = 0x1_0000_0000;
const EIGHT_TENS: u64 = 100_000_000;

pub(crate) fn show_signed<W: Write>(f: &mut Formatter<'_, W>, value: i128, mask: u128, radix: Radix) -> Result
    ensures passes { specs.fmt.Passes W-Write.failed f.old f.new result }
    ensures decimal {
        radix ≡ types.fmt-integer-Radix.Decimal
          → specs.fmt.Writes W-Write.written W-Write.failed (specs.decimal.of_integer value) f.old f.new result
    }
    ensures bits {
        let writes = λ (is_upper : Bool) (bits : ℕ).
          specs.fmt.WritesSome W-Write.written W-Write.failed
            (specs.fmt.signed (specs.writing.in_bits is_upper bits) value) f.old f.new result in
        elim radix [
          | types.fmt-integer-Radix.Binary ↦ writes false 1
          | types.fmt-integer-Radix.Octal ↦ writes false 3
          | types.fmt-integer-Radix.Decimal ↦ ⊤
          | types.fmt-integer-Radix.LowerHex ↦ writes false 4
          | types.fmt-integer-Radix.UpperHex ↦ writes true 4
        ]
    }
{
    if value >= 0 {
        return show(f, true, value as u128, radix);
    }
    let complement = (-1 - value) as u128;
    match radix {
        Radix::Decimal => show(f, false, complement + 1, radix),
        _ => show(f, true, mask ^ complement, radix),
    }
}

pub(crate) fn show<W: Write>(f: &mut Formatter<'_, W>, is_nonnegative: bool, magnitude: u128, radix: Radix) -> Result
    ensures passes { specs.fmt.Passes W-Write.failed f.old f.new result }
    ensures decimal {
        let digits = specs.decimal.of_natural magnitude in
        radix ≡ types.fmt-integer-Radix.Decimal
          → specs.fmt.Writes W-Write.written W-Write.failed
              (cond is_nonnegative digits (specs.decimal.minus ∷ digits)) f.old f.new result
    }
    ensures bits {
        let writes = λ (is_upper : Bool) (bits : ℕ). is_nonnegative ≡ true
          → specs.fmt.Writes W-Write.written W-Write.failed (specs.writing.in_bits is_upper bits magnitude)
              f.old f.new result in
        elim radix [
          | types.fmt-integer-Radix.Binary ↦ writes false 1
          | types.fmt-integer-Radix.Octal ↦ writes false 3
          | types.fmt-integer-Radix.Decimal ↦ ⊤
          | types.fmt-integer-Radix.LowerHex ↦ writes false 4
          | types.fmt-integer-Radix.UpperHex ↦ writes true 4
        ]
    }
{
    if magnitude <= 0xffff_ffff_ffff_ffff {
        return super::show(f, is_nonnegative, magnitude as u64, radix);
    }
    let Some(bits) = radix.digit_bits() else {
        let mut buffer = [0; ROOM];
        let start = spell_decimal(&mut buffer, magnitude);
        let whole: &[u8] = &buffer;
        return f.pad_integral(is_nonnegative, "", unsafe { str::from_utf8_unchecked(whole.split_at(start).1) });
    };
    let mut buffer = [0; 128];
    let start = match bits {
        1 => spell_all(&mut buffer, radix, 1, magnitude),
        3 => spell_all(&mut buffer, radix, 3, magnitude),
        _ => spell_all(&mut buffer, radix, 4, magnitude),
    };
    let whole: &[u8] = &buffer;
    f.pad_integral(is_nonnegative, radix.prefix(), unsafe { str::from_utf8_unchecked(whole.split_at(start).1) })
}

/// Eight digits a step, until the rest fits 64 bits.
pub(super) fn spell_decimal(buffer: &mut [u8; ROOM], magnitude: u128) -> usize
    ensures fits { result < 48 }
    ensures spells { drop result buffer.new ≡ specs.decimal.of_natural magnitude }
{
    let (mut end, mut rest) = (ROOM, magnitude);
    while rest > 0xffff_ffff_ffff_ffff {
        let (quotient, digits) = divide_by_eight_tens(rest);
        decimal::put_four(buffer, end, digits % 10_000);
        decimal::put_four(buffer, end - 4, digits / 10_000);
        rest = quotient;
        end -= 8;
    }
    decimal::spell(buffer, end, rest as u64)
}

/// Long division, of a half and then of two quarters. It avoids dividing 128 bits, which is slow.
#[inline]
fn divide_by_eight_tens(value: u128) -> (u128, u64)
    ensures { (result.0 ≡ value / 10 ^ 8) × (result.1 ≡ value % 10 ^ 8) }
{
    let high = (value >> 64) as u64;
    let low = (value - high as u128 * HALF) as u64;
    let middle = high % EIGHT_TENS * QUARTER + low / QUARTER;
    let last = middle % EIGHT_TENS * QUARTER + low % QUARTER;
    let quotient = (high / EIGHT_TENS) as u128 * HALF + (middle / EIGHT_TENS * QUARTER + last / EIGHT_TENS) as u128;
    (quotient, last % EIGHT_TENS)
}

#[inline(always)]
fn spell_all(buffer: &mut [u8; 128], radix: Radix, bits: u32, magnitude: u128) -> usize
    requires { (bits ≡ 1) ⊎ (bits ≡ 3) ⊎ (bits ≡ 4) }
    ensures fits { result < 128 }
    ensures is_utf8 { specs.str.is_utf8 (drop result buffer.new) ≡ true }
    ensures spells {
        let is_upper : Bool = elim radix [ types.fmt-integer-Radix.UpperHex ↦ true | _ ↦ false ] in
        drop result buffer.new ≡ specs.writing.in_bits is_upper bits magnitude
    }
{
    let (mut start, mut rest) = (127, magnitude);
    loop {
        let quotient = rest >> bits;
        let digit = (rest & 15) as u8 % (1 << bits);
        buffer[start] = radix.spell(digit);
        if quotient == 0 {
            return start;
        }
        rest = quotient;
        start -= 1;
    }
}
