//===-- X86ISelLowering.cpp - X86 DAG Lowering Implementation -------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Casts among floats and integers of up to 64 bits.

ghost { from Rattle.machine.types use Size };
ghost { from Rattle.mid.specs.Meaning use operand };
ghost { use Rattle.o3_tracking.specs.Floats };
ghost { from Rattle.to_mid.specs.Internal.Existing use Has, Makes };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use Gives, GivesIf, GivesIn, floats_of };
ghost { use Rattle.to_mid.specs.Internal.Words };
ghost { from Rattle.to_mid.specs.Internal.Words.Scalars use low_bit };

use crate::builder::{Builder, Word, number, word};
use crate::operator::float::{power_of_two, sign_bit};
use crate::operator::integer::{is_less, is_strict};
use crate::operator::{float, integer};
use crate::scalar::{I64, Int, U8, bytes_in};
use crate::vector;
use ids::Class;
use machine::{Float, Size, Width};
use mid::{BinOp, FloatCond, FloatOp, Inst, LaneOp, VectorOp};
use mir::Mode;

fn is_u64(int: Int) -> bool
    ensures { result ≡ Floats.is_u64 int.width int.signed }
{
    !int.signed && matches!(int.width, Width::W64)
}

/// Mid converts only signed integers, so an unsigned one takes a size with a bit to spare.
fn conversion_size(int: Int) -> Size
    ensures { result ≡ Floats.conversion_size int.width int.signed }
{
    match int.width {
        Width::W8 | Width::W16 => Size::S32,
        Width::W32 if int.signed => Size::S32,
        Width::W32 | Width::W64 => Size::S64,
    }
}

/// A number that an unsigned type has isn't negative, so an exact cast keeps its bits.
fn keeps_bits(mode: Mode, from: Int, to: Int) -> bool
    ensures { result ≡ Words.keeps_bits from to mode }
{
    is_strict(mode) && !(from.signed && to.signed)
}

pub(crate) fn int_to_int(out: &mut Builder, mode: Mode, from: Int, to: Int, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        GivesIf out.old out.new result
          (λ regs. Words.can_cast from to mode (operand regs value))
          λ regs. Words.cast from to mode (operand regs value)
    }
    ensures exists { Makes out.old out.new result }
{
    if let Mode::Saturating = mode {
        let clamped = clamp(out, from, to, value);
        return wrap(out, from, to, clamped);
    }

    if !keeps_bits(mode, from, to) {
        wrap(out, from, to, value)
    } else if bytes_in(to.width) < bytes_in(from.width) {
        out.assume_fits(to.width, value)
    } else {
        value
    }
}

/// The mask changes nothing, and tells the optimizer that a stored `bool` is 0 or 1.
pub(crate) fn bool_to_int(out: &mut Builder, mode: Mode, to: Int, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        GivesIf out.old out.new result
          (λ regs. Words.can_cast Words.u8 to mode (low_bit (operand regs value)))
          λ regs. Words.cast Words.u8 to mode (low_bit (operand regs value))
    }
    ensures exists { Makes out.old out.new result }
{
    let bit = out.binary(BinOp::And, Size::S32, value, number(1));
    int_to_int(out, mode, U8, to, bit)
}

fn wrap(out: &mut Builder, from: Int, to: Int, value: Word) -> Word
    requires { Has out.old value }
    ensures value { Gives out.old out.new result λ regs. Words.wrap from to (operand regs value) }
    ensures exists { Makes out.old out.new result }
{
    if bytes_in(to.width) < bytes_in(from.width) {
        return out.truncate(to.width, value);
    }
    if bytes_in(to.width) == bytes_in(from.width) || !from.signed {
        return value;
    }

    let extended = out.sign_extend(from.width, to.size(), value);
    integer::narrow(out, to, extended)
}

/// The nearest number that both types have, as a `from`.
fn clamp(out: &mut Builder, from: Int, to: Int, value: Word) -> Word
    requires { Has out.old value }
    ensures value { Gives out.old out.new result λ regs. Words.clamp from to (operand regs value) }
    ensures exists { Makes out.old out.new result }
{
    let ceiling = to.largest().min(from.largest());
    let largest = number(ceiling);
    let capped = out.select(Class::Int, is_less(from, largest, value), largest, value);
    if !from.signed {
        return capped;
    }

    let floor = if to.signed {
        from.all_ones() - ceiling
    } else {
        0
    };
    let smallest = number(floor);
    out.select(
        Class::Int,
        is_less(from, capped, smallest),
        smallest,
        capped,
    )
}

pub(crate) fn float_to_float(out: &mut Builder, from: Float, to: Float, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        Gives out.old out.new result λ regs. Floats.float_to_float from to (operand regs value)
    }
    ensures exists { Makes out.old out.new result }
{
    if from == to {
        return value;
    }

    let src = out.register(Class::Float, value);
    let dst = out.next_register();
    word(out.define(Class::Float, Inst::FloatToFloat { to, dst, src }))
}

pub(crate) fn int_to_float(out: &mut Builder, from: Int, to: Float, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        GivesIn out.old out.new result
          (λ world regs.
            Floats.can_convert_int (floats_of world) to from.width from.signed (operand regs value))
          λ world regs.
            Floats.int_to_float (floats_of world) to from.width from.signed (operand regs value)
    }
    ensures exists { Makes out.old out.new result }
{
    if is_u64(from) {
        return u64_to_float(out, to, value);
    }

    let extended = integer::extend(out, from, from.size(), value);
    signed_to_float(out, conversion_size(from), to, extended)
}

fn u64_to_float(out: &mut Builder, to: Float, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        GivesIn out.old out.new result
          (λ world regs. Floats.can_convert_u64 (floats_of world) to (operand regs value))
          λ world regs. Floats.u64_to_float (floats_of world) to (operand regs value)
    }
    ensures exists { Makes out.old out.new result }
{
    match to {
        Float::F32 => by_half(out, to, value),
        Float::F64 => by_parts(out, value),
    }
}

/// Each half of the number becomes the low digits of a float, the low one of 2^52 and the high one
/// of 2^84. Taking both powers from the second is exact, so only the sum rounds.
fn by_parts(out: &mut Builder, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        GivesIn out.old out.new result
          (λ world regs. Floats.can_join_parts (floats_of world) (operand regs value))
          λ world regs. Floats.by_parts (floats_of world) (operand regs value)
    }
    ensures exists { Makes out.old out.new result }
{
    let tops = out.in_class(Class::Float, number(0x4530_0000_4330_0000));
    let halves = out.in_class(Class::Float, value);
    let low = zip(out, VectorOp::ZipLow, halves, tops);
    let high = zip(out, VectorOp::ZipHigh, halves, tops);
    let powers = number(0x4530_0000_0010_0000);
    let lowered = float::float_arithmetic(out, FloatOp::Sub, Float::F64, high, powers);
    float::float_arithmetic(out, FloatOp::Add, Float::F64, low, lowered)
}

fn zip(out: &mut Builder, op: VectorOp, left: Word, right: Word) -> Word
    requires { Has out.old left × Has out.old right }
    ensures value {
        GivesIn out.old out.new result
          (λ _ _. true)
          λ world regs. Floats.zip (floats_of world) op (operand regs left) (operand regs right)
    }
    ensures exists { Makes out.old out.new result }
{
    vector::line(
        out,
        Class::Float,
        LaneOp::Vector { op },
        Width::W32,
        left,
        right,
    )
}

/// A large one is halved, keeping its lowest bit so that it rounds the same way, and doubled.
fn by_half(out: &mut Builder, to: Float, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        GivesIn out.old out.new result
          (λ _ regs.
            Floats.is_clean to
              (Floats.signed_to_float to Size.S64 (Floats.fitting (operand regs value))))
          λ world regs. Floats.by_half (floats_of world) to (operand regs value)
    }
    ensures exists { Makes out.old out.new result }
{
    let is_large = is_less(I64, value, number(0));
    let shifted = out.whole(BinOp::Shr, value, number(1));
    let lowest = out.whole(BinOp::And, value, number(1));
    let half = out.whole(BinOp::Or, shifted, lowest);

    let fitting = out.select(Class::Int, is_large, half, value);
    let converted = signed_to_float(out, Size::S64, to, fitting);
    let doubled = float::float_arithmetic(out, FloatOp::Add, to, converted, converted);
    out.select(Class::Float, is_large, doubled, converted)
}

pub(crate) fn signed_to_float(out: &mut Builder, s: Size, f: Float, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        Gives out.old out.new result λ regs. Floats.signed_to_float f s (operand regs value)
    }
    ensures exists { Makes out.old out.new result }
{
    let src = out.register(Class::Int, value);
    let dst = out.next_register();
    word(out.define(Class::Float, Inst::IntToFloat { f, s, dst, src }))
}

/// Rounds toward zero. The result is arbitrary if it doesn't fit.
pub(crate) fn float_to_int(out: &mut Builder, from: Float, to: Int, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        GivesIn out.old out.new result
          (λ _ regs. Floats.can_convert_float from to.width to.signed (operand regs value))
          λ world regs.
            Floats.float_to_int (floats_of world) from to.width to.signed (operand regs value)
    }
    ensures exists { Makes out.old out.new result }
{
    if is_u64(to) {
        return float_to_u64(out, from, value);
    }

    let signed = float_to_signed(out, from, conversion_size(to), value);
    out.truncate(to.width, signed)
}

fn float_to_u64(out: &mut Builder, from: Float, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        GivesIn out.old out.new result
          (λ _ regs. Floats.is_clean from (operand regs value))
          λ world regs. Floats.float_to_u64 (floats_of world) from (operand regs value)
    }
    ensures exists { Makes out.old out.new result }
{
    let signed = float_to_signed(out, from, Size::S64, value);
    let limit = number(power_of_two(from, 63));
    let excess = float::float_arithmetic(out, FloatOp::Sub, from, value, limit);
    let rest = float_to_signed(out, from, Size::S64, excess);
    let large = out.whole(BinOp::Xor, rest, number(I64.smallest()));

    let fits = float::float_test(out, FloatCond::Lt, from, value, limit);
    out.select(Class::Int, fits, signed, large)
}

fn float_to_signed(out: &mut Builder, f: Float, s: Size, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        GivesIn out.old out.new result
          (λ _ _. true)
          λ world regs. Floats.float_to_signed (floats_of world) f s (operand regs value)
    }
    ensures exists { Makes out.old out.new result }
{
    let src = out.register(Class::Float, value);
    let dst = out.next_register();
    word(out.define(Class::Int, Inst::FloatToInt { f, s, dst, src }))
}

/// The first number above the type's range.
fn range_end(format: Float, int: Int) -> u64
    ensures { result ≡ Floats.range_end format int.width int.signed }
{
    power_of_two(format, int.last_bit() + !int.signed as u64)
}

fn range_start(format: Float, int: Int) -> u64
    ensures { result ≡ Floats.range_start format int.width int.signed }
{
    if int.signed {
        sign_bit(format) | range_end(format, int)
    } else {
        0
    }
}

fn digits(format: Float) -> u64
    ensures { result ≡ Floats.digits format }
{
    match format {
        Float::F32 => 24,
        Float::F64 => 53,
    }
}

/// Whether the format has the type's largest number.
fn has_top(format: Float, int: Int) -> bool
    ensures { result ≡ Floats.has_top format int.width int.signed }
{
    int.last_bit() + !int.signed as u64 <= digits(format)
}

fn range_top(format: Float, int: Int) -> u64
    requires { Floats.has_top format int.width int.signed ≡ true }
    ensures { result ≡ Floats.range_top format int.width int.signed }
{
    let places = int.last_bit() + !int.signed as u64;
    range_end(format, int) - (1 << (digits(format) - places))
}

/// A NaN is above nothing, so it starts as the type's smallest number.
pub(crate) fn saturate_float(out: &mut Builder, from: Float, to: Int, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        GivesIn out.old out.new result
          (λ _ regs. Floats.can_convert_float from to.width to.signed (operand regs value))
          λ world regs.
            Floats.saturate (floats_of world) from to.width to.signed (operand regs value)
    }
    ensures exists { Makes out.old out.new result }
{
    let start = number(range_start(from, to));
    let is_above = float::float_test(out, FloatCond::Lt, from, start, value);
    let raised = out.select(Class::Float, is_above, value, start);
    let capped = cap(out, from, to, raised);
    if !to.signed {
        return capped;
    }

    let is_number = float::float_test(out, FloatCond::Le, from, value, value);
    out.select(Class::Int, is_number, capped, number(0))
}

/// Converts a number that isn't below the type's range.
fn cap(out: &mut Builder, from: Float, to: Int, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        GivesIn out.old out.new result
          (λ _ regs. Floats.can_convert_float from to.width to.signed (operand regs value))
          λ world regs. Floats.cap (floats_of world) from to.width to.signed (operand regs value)
    }
    ensures exists { Makes out.old out.new result }
{
    if has_top(from, to) {
        let top = number(range_top(from, to));
        let is_below = float::float_test(out, FloatCond::Lt, from, value, top);
        let inside = out.select(Class::Float, is_below, value, top);
        return float_to_int(out, from, to, inside);
    }

    let converted = float_to_int(out, from, to, value);
    let end = number(range_end(from, to));
    let is_high = float::float_test(out, FloatCond::Le, from, end, value);
    out.select(Class::Int, is_high, number(to.largest()), converted)
}
