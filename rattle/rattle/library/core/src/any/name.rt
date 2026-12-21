// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type's name, which its witness carries in const arguments.
//!
//! Each function here writes as much as fits, from `at` on, and gives where the whole would end.

use super::spelling::Arguments;
use crate::intrinsics::truncating_cast;
use crate::marker::PhantomData;

const END: u8 = 0;

// Each hole stands for the next argument. The first is for a type or an unsigned number.
const HOLE: u8 = 1;
const BOOL_HOLE: u8 = 2;
const CHAR_HOLE: u8 = 3;
const I8_HOLE: u8 = 4;
const I16_HOLE: u8 = 5;
const I32_HOLE: u8 = 6;
const I64_HOLE: u8 = 7;

/// Sixteen bytes of a name, four to a number with the first highest, and then the rest.
#[lang = "letters"]
pub struct Letters<const A: usize, const B: usize, const C: usize, const D: usize, Rest>(
    PhantomData<Rest>,
);

pub trait Template {
    fn byte(index: usize) -> u8;
}

impl Template for () {
    fn byte(_index: usize) -> u8 {
        END
    }
}

impl<const A: usize, const B: usize, const C: usize, const D: usize, Rest: Template> Template
    for Letters<A, B, C, D, Rest>
{
    fn byte(index: usize) -> u8 {
        if index < 16 { byte_among(A, B, C, D, index) } else { Rest::byte(index.wrapping_sub(16)) }
    }
}

#[inline(never)]
fn byte_among(a: usize, b: usize, c: usize, d: usize, index: usize) -> u8 {
    let word = match index / 4 {
        0 => a,
        1 => b,
        2 => c,
        _ => d,
    };
    truncating_cast(match index % 4 {
        0 => word >> 24,
        1 => word >> 16,
        2 => word >> 8,
        _ => word,
    })
}

#[partial]
pub(super) fn write_template<N: Template, A: Arguments>(out: &mut [u8], mut at: usize) -> usize {
    let (mut index, mut holes) = (0usize, 0usize);
    loop {
        match N::byte(index) {
            END => return at,
            hole @ HOLE..=I64_HOLE => {
                at = A::write(holes, hole, out, at);
                holes = holes.wrapping_add(1);
            }
            byte => at = write_byte(byte, out, at),
        }
        index = index.wrapping_add(1);
    }
}

#[partial]
pub(super) fn write_constant(bits: usize, hole: u8, out: &mut [u8], at: usize) -> usize {
    match hole {
        BOOL_HOLE => write_text(if bits == 0 { "false" } else { "true" }, out, at),
        CHAR_HOLE if let Some(c) = char::from_u32(truncating_cast(bits)) => write_char(c, out, at),
        I8_HOLE => write_signed(bits, 0xff, out, at),
        I16_HOLE => write_signed(bits, 0xffff, out, at),
        I32_HOLE => write_signed(bits, 0xffff_ffff, out, at),
        I64_HOLE => write_signed(bits, !0, out, at),
        _ => write_number(bits, out, at),
    }
}

#[partial]
fn write_char(c: char, out: &mut [u8], mut at: usize) -> usize {
    at = write_byte(b'\'', out, at);
    for shown in c.escape_debug() {
        at = write_text(shown.encode_utf8(&mut [0; 4]), out, at);
    }
    write_byte(b'\'', out, at)
}

/// `mask` has all the bits of the number's type.
#[partial]
fn write_signed(bits: usize, mask: usize, out: &mut [u8], at: usize) -> usize {
    if bits <= mask / 2 {
        return write_number(bits, out, at);
    }
    let after_sign = write_byte(b'-', out, at);
    write_number(bits.wrapping_neg() & mask, out, after_sign)
}

#[partial]
fn write_number(number: usize, out: &mut [u8], mut at: usize) -> usize {
    // It is at most 20 calls deep.
    if number >= 10 {
        at = write_number(number / 10, out, at);
    }
    write_byte(b'0' | truncating_cast::<usize, u8>(number % 10), out, at)
}

#[partial]
fn write_text(text: &str, out: &mut [u8], mut at: usize) -> usize {
    for &byte in text.as_bytes() {
        at = write_byte(byte, out, at);
    }
    at
}

fn write_byte(byte: u8, out: &mut [u8], at: usize) -> usize {
    if let Some(place) = out.get_mut(at) {
        *place = byte;
    }
    at.saturating_add(1)
}
