// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Showing integers of up to 64 bits.

pub(super) mod exponent;
pub(super) mod wide;

use crate::fmt::{Formatter, Result, Write};
use crate::third_party::digits::decimal;
use core::str;

#[derive(Clone, Copy)]
pub(super) enum Radix {
    Binary,
    Octal,
    Decimal,
    LowerHex,
    UpperHex,
}

/// Only a decimal has a sign. Any other radix shows a negative number's bits, which `mask` covers.
pub(super) fn show_signed<W: Write>(f: &mut Formatter<'_, W>, value: i64, mask: u64, radix: Radix) -> Result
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
        return show(f, true, value as u64, radix);
    }
    let complement = (-1 - value) as u64;
    match radix {
        Radix::Decimal => show(f, false, complement + 1, radix),
        _ => show(f, true, mask ^ complement, radix),
    }
}

pub(super) fn show<W: Write>(f: &mut Formatter<'_, W>, is_nonnegative: bool, magnitude: u64, radix: Radix) -> Result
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
    let Some(bits) = radix.digit_bits() else {
        let mut buffer = [0; decimal::ROOM];
        let start = decimal::spell(&mut buffer, decimal::ROOM, magnitude);
        let whole: &[u8] = &buffer;
        return f.pad_integral(is_nonnegative, "", unsafe { str::from_utf8_unchecked(whole.split_at(start).1) });
    };
    let mut buffer = [0; 64];
    // Each loop shifts by a constant.
    let start = match bits {
        1 => radix.spell_all(&mut buffer, 1, magnitude),
        3 => radix.spell_all(&mut buffer, 3, magnitude),
        _ => radix.spell_all(&mut buffer, 4, magnitude),
    };
    let whole: &[u8] = &buffer;
    f.pad_integral(is_nonnegative, radix.prefix(), unsafe { str::from_utf8_unchecked(whole.split_at(start).1) })
}

impl Radix {
    fn prefix(self) -> &'static str {
        match self {
            Radix::Binary => "0b",
            Radix::Octal => "0o",
            Radix::Decimal => "",
            Radix::LowerHex | Radix::UpperHex => "0x",
        }
    }

    /// How many bits a digit stands for, if the radix is a power of two.
    #[inline]
    fn digit_bits(self) -> Option<u32>
        ensures {
            result ≡ elim self [
              | types.fmt-integer-Radix.Binary ↦ Some 1
              | types.fmt-integer-Radix.Octal ↦ Some 3
              | types.fmt-integer-Radix.Decimal ↦ None
              | _ ↦ Some 4
            ]
        }
    {
        match self {
            Radix::Binary => Some(1),
            Radix::Octal => Some(3),
            Radix::Decimal => None,
            Radix::LowerHex | Radix::UpperHex => Some(4),
        }
    }

    /// Writes the digits at the end, and returns where they start.
    #[inline(always)]
    fn spell_all(self, buffer: &mut [u8; 64], bits: u32, magnitude: u64) -> usize
        requires { (bits ≡ 1) ⊎ (bits ≡ 3) ⊎ (bits ≡ 4) }
        ensures fits { result < 64 }
        ensures is_utf8 { specs.str.is_utf8 (drop result buffer.new) ≡ true }
        ensures spells {
            let is_upper : Bool = elim self [ types.fmt-integer-Radix.UpperHex ↦ true | _ ↦ false ] in
            drop result buffer.new ≡ specs.writing.in_bits is_upper bits magnitude
        }
    {
        let (mut start, mut rest) = (63, magnitude);
        loop {
            let quotient = rest >> bits;
            let digit = rest % (1 << bits);
            buffer[start] = self.spell(digit as u8);
            if quotient == 0 {
                return start;
            }
            rest = quotient;
            start -= 1;
        }
    }

    #[inline]
    fn spell(self, digit: u8) -> u8
        requires { digit < 16 }
        ensures ascii { result < 0x80 }
        ensures symbol {
            result ≡ specs.writing.symbol (elim self [ types.fmt-integer-Radix.UpperHex ↦ true | _ ↦ false ]) digit
        }
    {
        let symbols = match self {
            Radix::UpperHex => b"0123456789ABCDEF",
            _ => b"0123456789abcdef",
        };
        symbols[digit as usize]
    }
}
