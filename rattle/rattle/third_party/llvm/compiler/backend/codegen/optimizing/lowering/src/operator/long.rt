//===-- TargetLowering.cpp - Implement the TargetLowering class -----------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Operators on integers of 128 bits, as pairs of words.

ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.to_mid.specs.Internal.Assigning use Declines };
ghost { from Rattle.to_mid.specs.Internal.Existing use AreAfter, Has, HasLong, Makes, MakesLong };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use Gives };
ghost { use Rattle.to_mid.specs.Internal.Words.Long as Halves };
ghost { from Rattle.to_mid.specs.Internal.Words.Long use GivesHalves, GivesHalvesIf, halves_in };

pub(crate) mod checked;
pub(crate) mod convert;
mod counts;
mod division;
mod folding;
mod reciprocal;
pub(crate) mod whole;

use crate::Declined;
use crate::builder::{Builder, Word, is_true, number, test};
use crate::operator::integer::{condition, is_less};
use crate::operator::{bits, integer, overflow};
use crate::scalar::{Int, U64};
use ids::Class;
use machine::{Size, Width};
use mid::{BinOp, Cond};
use mir::{BinaryOp, Mode, UnaryOp};

#[derive(Clone, Copy)]
pub struct Long {
    pub low: Word,
    pub high: Word,
}

pub fn long(low: Word, high: Word) -> Long
    ensures { (result.low ≡ low) × (result.high ≡ high) }
{
    Long { low, high }
}

pub(crate) fn widen(out: &mut Builder, int: Int, value: Word) -> Long
    requires { Has out.old value }
    ensures value {
        GivesHalves out.old out.new result λ regs. Halves.widen int (operand regs value)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let low = integer::extend(out, int, Size::S64, value);
    long(low, overflow::high_word(out, int.signed, low))
}

/// A comparison's result is in the low word.
pub(crate) fn long_binary(
    out: &mut Builder,
    op: BinaryOp,
    signed: bool,
    left: Long,
    right: Long,
) -> Long
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        Halves.covers_binary op ≡ true
        → GivesHalvesIf out.old out.new result
            (λ regs. Halves.can_operate op signed (halves_in regs right))
            λ regs. Halves.binary op signed (halves_in regs left) (halves_in regs right)
    }
    ensures declined { Halves.covers_binary op ≡ false → Declines out.old out.new }
    ensures exists { MakesLong out.old out.new result }
{
    if let (Some(on_high), Some(on_low)) = (condition(op, signed), condition(op, false)) {
        return long(long_compare(out, on_high, on_low, left, right), number(0));
    }

    match op {
        BinaryOp::Add(Mode::Strict | Mode::Wrapping) => long_add(out, left, right),
        BinaryOp::Sub(Mode::Strict | Mode::Wrapping) => long_sub(out, left, right),
        BinaryOp::Mul(Mode::Strict | Mode::Wrapping) => long_mul(out, left, right),
        BinaryOp::Add(Mode::Saturating) => checked::saturating(
            out,
            BinOp::Add,
            signed,
            left,
            right,
        ),
        BinaryOp::Sub(Mode::Saturating) => checked::saturating(
            out,
            BinOp::Sub,
            signed,
            left,
            right,
        ),
        BinaryOp::Mul(Mode::Saturating) => checked::saturating(
            out,
            BinOp::Mul,
            signed,
            left,
            right,
        ),
        BinaryOp::Div(Mode::Strict | Mode::Wrapping) => {
            division::quotient(out, signed, left, right)
        }
        BinaryOp::Rem(Mode::Strict | Mode::Wrapping) => {
            division::remainder(out, signed, left, right)
        }
        BinaryOp::Min(Mode::Strict | Mode::Wrapping) => {
            other_if_less(out, signed, right, left, left, right)
        }
        BinaryOp::Max(Mode::Strict | Mode::Wrapping) => {
            other_if_less(out, signed, left, right, left, right)
        }
        BinaryOp::BitAnd => on_each_word(out, BinOp::And, left, right),
        BinaryOp::BitOr => on_each_word(out, BinOp::Or, left, right),
        BinaryOp::BitXor => on_each_word(out, BinOp::Xor, left, right),
        BinaryOp::Shl(_) => long_shift_left(out, left, right.low),
        BinaryOp::Shr(_) => long_shift_right(out, signed, left, right.low),
        _ => long(out.decline(Declined::Long), number(0)),
    }
}

pub(crate) fn long_unary(out: &mut Builder, op: UnaryOp, value: Long) -> Long
    requires { HasLong out.old value }
    ensures value {
        Halves.covers_unary op ≡ true
        → GivesHalves out.old out.new result λ regs. Halves.unary op (halves_in regs value)
    }
    ensures declined { Halves.covers_unary op ≡ false → Declines out.old out.new }
    ensures exists { MakesLong out.old out.new result }
{
    match op {
        UnaryOp::Neg => long_sub(out, long(number(0), number(0)), value),
        UnaryOp::Not => on_each_word(
            out,
            BinOp::Xor,
            value,
            long(number(u64::MAX), number(u64::MAX)),
        ),
        UnaryOp::Abs(Mode::Strict | Mode::Wrapping) => division::negated_by(out, value.high, value),
        UnaryOp::LeadingZeros => counts::leading_zeros(out, value),
        UnaryOp::TrailingZeros => counts::trailing_zeros(out, value),
        UnaryOp::CountOnes => counts::count_ones(out, value),
        UnaryOp::SwapBytes => counts::swap_bytes(out, value),
        UnaryOp::ReverseBits => counts::reverse_bits(out, value),
        _ => long(out.decline(Declined::Long), number(0)),
    }
}

/// `other` if `low` is less than `high`, and otherwise `first`.
fn other_if_less(
    out: &mut Builder,
    signed: bool,
    low: Long,
    high: Long,
    first: Long,
    other: Long,
) -> Long
    requires {
        HasLong out.old low × HasLong out.old high × HasLong out.old first × HasLong out.old other
    }
    ensures value {
        GivesHalves out.old out.new result λ regs.
          Halves.other_if_less signed
            (halves_in regs low)
            (halves_in regs high)
            (halves_in regs first)
            (halves_in regs other)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let on_high = if signed { Cond::Slt } else { Cond::Ult };
    let is_less = is_true(long_compare(out, on_high, Cond::Ult, low, high));
    let picked = out.select(Class::Int, is_less, other.low, first.low);
    long(
        picked,
        out.select(Class::Int, is_less, other.high, first.high),
    )
}

fn on_each_word(out: &mut Builder, op: BinOp, left: Long, right: Long) -> Long
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        GivesHalves out.old out.new result
          λ regs. Halves.on_each_word op (halves_in regs left) (halves_in regs right)
    }
    ensures is_new { AreAfter out.old result }
    ensures exists { MakesLong out.old out.new result }
{
    let low = out.whole(op, left.low, right.low);
    long(low, out.whole(op, left.high, right.high))
}

fn long_compare(out: &mut Builder, on_high: Cond, on_low: Cond, left: Long, right: Long) -> Word
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        Gives out.old out.new result
          λ regs. Halves.compare on_high on_low (halves_in regs left) (halves_in regs right)
    }
    ensures exists { Makes out.old out.new result }
{
    let by_low = out.flag(test(on_low, Width::W64, left.low, right.low));
    let by_high = out.flag(test(on_high, Width::W64, left.high, right.high));
    out.select(
        Class::Int,
        test(Cond::Eq, Width::W64, left.high, right.high),
        by_low,
        by_high,
    )
}

pub(crate) fn long_add(out: &mut Builder, left: Long, right: Long) -> Long
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        GivesHalves out.old out.new result
          λ regs. Halves.add (halves_in regs left) (halves_in regs right)
    }
    ensures is_new { AreAfter out.old result }
    ensures exists { MakesLong out.old out.new result }
{
    let sums = on_each_word(out, BinOp::Add, left, right);
    let carry = out.flag(is_less(U64, sums.low, left.low));
    long(sums.low, out.whole(BinOp::Add, sums.high, carry))
}

fn long_sub(out: &mut Builder, left: Long, right: Long) -> Long
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        GivesHalves out.old out.new result
          λ regs. Halves.subtract (halves_in regs left) (halves_in regs right)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let differences = on_each_word(out, BinOp::Sub, left, right);
    let borrow = out.flag(is_less(U64, left.low, right.low));
    long(
        differences.low,
        out.whole(BinOp::Sub, differences.high, borrow),
    )
}

fn long_mul(out: &mut Builder, left: Long, right: Long) -> Long
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        GivesHalves out.old out.new result
          λ regs. Halves.multiply (halves_in regs left) (halves_in regs right)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let low = out.whole(BinOp::Mul, left.low, right.low);
    let carried = overflow::high_product(out, false, left.low, right.low);
    let crossed = on_each_word(out, BinOp::Mul, left, long(right.high, right.low));
    let both = out.whole(BinOp::Add, crossed.low, crossed.high);
    long(low, out.whole(BinOp::Add, carried, both))
}

fn long_shift_left(out: &mut Builder, value: Long, amount: Word) -> Long
    requires { HasLong out.old value × Has out.old amount }
    ensures value {
        GivesHalves out.old out.new result
          λ regs. Halves.shift_left (halves_in regs value) (operand regs amount)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let low = out.whole(BinOp::Shl, value.low, amount);
    let high = bits::funnel_shift(out, true, U64, value.high, value.low, amount);
    by_amount(out, amount, long(low, high), long(number(0), low))
}

fn long_shift_right(out: &mut Builder, signed: bool, value: Long, amount: Word) -> Long
    requires { HasLong out.old value × Has out.old amount }
    ensures value {
        GivesHalves out.old out.new result
          λ regs. Halves.shift_right signed (halves_in regs value) (operand regs amount)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let low = bits::funnel_shift(out, false, U64, value.high, value.low, amount);
    let high = bits::shift_right(
        out,
        Int {
            width: Width::W64,
            signed,
        },
        value.high,
        amount,
    );
    let fill = overflow::high_word(out, signed, value.high);
    by_amount(out, amount, long(low, high), long(high, fill))
}

/// Picks by whether a shift's amount, modulo 128, is below 64.
fn by_amount(out: &mut Builder, amount: Word, near: Long, far: Long) -> Long
    requires { Has out.old amount × HasLong out.old near × HasLong out.old far }
    ensures value {
        GivesHalves out.old out.new result
          λ regs. Halves.by_amount (operand regs amount) (halves_in regs near) (halves_in regs far)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let bit = out.binary(BinOp::And, Size::S32, amount, number(64));
    let is_near = test(Cond::Eq, Width::W32, bit, number(0));
    let low = out.select(Class::Int, is_near, near.low, far.low);
    long(low, out.select(Class::Int, is_near, near.high, far.high))
}
