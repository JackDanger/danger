// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `{}` with no options, which needs no memory.

use crate::fmt::{Formatter, Result, Write};
use crate::third_party::digits::decimal::{self, ROOM};
use core::str;
use core::str::print_float::{ONES, f32_digits, f64_digits};

pub(super) fn show_f32<W: Write>(f: &mut Formatter<'_, W>, value: f32) -> Result
    ensures {
        specs.fmt.Writes W-Write.written W-Write.failed
          (specs.float_digits.text specs.float_digits.binary32 (specs.bits.of_f32 value)) f.old f.new result
    }
{
    let bits = value.to_bits();
    show(
        f,
        bits < 0x8000_0000,
        f32_digits(value),
        bits % 0x80_0000 == 0,
    )
}

pub(super) fn show_f64<W: Write>(f: &mut Formatter<'_, W>, value: f64) -> Result
    ensures {
        specs.fmt.Writes W-Write.written W-Write.failed
          (specs.float_digits.text specs.float_digits.binary64 (specs.f64.to_bits value)) f.old f.new result
    }
{
    let bits = value.to_bits();
    show(
        f,
        bits < 0x8000_0000_0000_0000,
        f64_digits(value),
        bits % 0x10_0000_0000_0000 == 0,
    )
}

fn show<W: Write>(
    f: &mut Formatter<'_, W>,
    is_nonnegative: bool,
    digits: Option<(u64, usize)>,
    has_no_fraction: bool,
) -> Result
    requires { elim digits [ Some it ↦ specs.float_steps.AreInRange it.0 it.1 | None ↦ ⊤ ] }
    ensures {
        let sign : List ℕ = cond is_nonnegative [] [ specs.decimal.minus ] in
        let text : List ℕ = elim digits [
          | Some it ↦ sign ++ specs.float_digits.without_exponent it.0 it.1
          | None ↦ cond has_no_fraction (sign ++ [ 105, 110, 102 ]) [ 78, 97, 78 ]
        ] in
        specs.fmt.Writes W-Write.written W-Write.failed text f.old f.new result
    }
{
    if let (None, false) = (digits, has_no_fraction) {
        return f.write_str("NaN");
    }
    if !is_nonnegative {
        f.write_str("-")?;
    }
    match digits {
        Some((digits, place)) => write_digits(f, digits, place),
        None => f.write_str("inf"),
    }
}

fn write_digits<W: Write>(f: &mut Formatter<'_, W>, digits: u64, place: usize) -> Result
    requires { specs.float_steps.AreInRange digits place }
    ensures {
        specs.fmt.Writes W-Write.written W-Write.failed (specs.float_digits.without_exponent digits place)
          f.old f.new result
    }
{
    let mut buffer = [0; ROOM];
    let start = decimal::spell(&mut buffer, ROOM, digits);
    let whole: &[u8] = &buffer;
    let text = whole.split_at(start).1;
    if place <= ONES {
        write_ascii(f, text)?;
        return write_zeros(f, ONES - place);
    }

    let places = place - ONES;
    if places < text.len() {
        let (before, after) = text.split_at(text.len() - places);
        write_ascii(f, before)?;
        f.write_str(".")?;
        return write_ascii(f, after);
    }
    f.write_str("0.")?;
    write_zeros(f, places - text.len())?;
    write_ascii(f, text)
}

pub(crate) fn write_zeros<W: Write>(f: &mut Formatter<'_, W>, mut count: usize) -> Result
    ensures {
        specs.fmt.Writes W-Write.written W-Write.failed (specs.str.repeated count [ specs.decimal.digit 0 ])
          f.old f.new result
    }
{
    let zeros = [b'0'; 64];
    while count > 0 {
        let len = if count < 64 { count } else { 64 };
        write_ascii(f, zeros.as_slice().split_at(len).0)?;
        count -= len;
    }
    Ok(())
}

#[inline]
fn write_ascii<W: Write>(f: &mut Formatter<'_, W>, digits: &[u8]) -> Result
    requires { specs.decimal.AreDigits digits.now }
    ensures { specs.fmt.Writes W-Write.written W-Write.failed digits.now f.old f.new result }
{
    f.write_str(unsafe { str::from_utf8_unchecked(digits) })
}
