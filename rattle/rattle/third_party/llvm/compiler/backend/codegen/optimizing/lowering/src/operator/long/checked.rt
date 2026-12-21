//===----- LegalizeIntegerTypes.cpp - Legalization of integer types -------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Sums, differences and products of 128-bit integers, with a flag for overflow.

ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.to_mid.specs.Internal.Existing use Has, HasLong, Makes, MakesLong };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use Gives };
ghost { use Rattle.to_mid.specs.Internal.Words.Long as Halves };
ghost { from Rattle.to_mid.specs.Internal.Words.Long use GivesChecked, GivesHalves, halves_in };

use super::division::negated_by;
use super::{Long, long, long_add, long_compare, long_mul, long_sub};
use crate::builder::{Builder, Word, is_true, number, test};
use crate::operator::integer::is_less;
use crate::operator::overflow::{differs_from_both, high_product};
use crate::scalar::{I64, U64};
use ids::Class;
use machine::Width;
use mid::{BinOp, Cond};

/// The wrapped result of `Add`, `Sub` or else `Mul`, and whether the exact one is out of range.
pub(crate) fn overflowing(
    out: &mut Builder,
    op: BinOp,
    signed: bool,
    left: Long,
    right: Long,
) -> (Long, Word)
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        GivesChecked out.old out.new result
          λ regs. Halves.checked op signed (halves_in regs left) (halves_in regs right)
    }
    ensures exists { MakesLong out.old out.new result.0 × Has out.new result.1 }
{
    match (op, signed) {
        (BinOp::Add, false) => natural_sum(out, left, right),
        (BinOp::Add, true) => signed_sum(out, left, right),
        (BinOp::Sub, false) => natural_difference(out, left, right),
        (BinOp::Sub, true) => signed_difference(out, left, right),
        (_, false) => natural_product(out, left, right),
        (_, true) => signed_product(out, left, right),
    }
}

pub(super) fn saturating(
    out: &mut Builder,
    op: BinOp,
    signed: bool,
    left: Long,
    right: Long,
) -> Long
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        GivesHalves out.old out.new result
          λ regs. Halves.saturating op signed (halves_in regs left) (halves_in regs right)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let (wrapped, flag) = overflowing(out, op, signed, left, right);
    let bound = bound(out, op, signed, left, right);
    let low = out.select(Class::Int, is_true(flag), bound.low, wrapped.low);
    long(
        low,
        out.select(Class::Int, is_true(flag), bound.high, wrapped.high),
    )
}

/// The end of the range that an overflow passes.
fn bound(out: &mut Builder, op: BinOp, signed: bool, left: Long, right: Long) -> Long
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        GivesHalves out.old out.new result
          λ regs. Halves.bound op signed (halves_in regs left) (halves_in regs right)
    }
    ensures exists { MakesLong out.old out.new result }
{
    match (op, signed) {
        (BinOp::Sub, false) => long(number(0), number(0)),
        (_, false) => long(number(u64::MAX), number(u64::MAX)),
        (BinOp::Add | BinOp::Sub, true) => extreme(out, left.high),
        (_, true) => {
            let sign = out.whole(BinOp::Xor, left.high, right.high);
            extreme(out, sign)
        }
    }
}

/// The least number if `sign` is negative, and otherwise the greatest.
pub(super) fn extreme(out: &mut Builder, sign: Word) -> Long
    requires { Has out.old sign }
    ensures value { GivesHalves out.old out.new result λ regs. Halves.extreme (operand regs sign) }
    ensures exists { MakesLong out.old out.new result }
{
    let is_negative = is_less(I64, sign, number(0));
    let low = out.select(Class::Int, is_negative, number(0), number(u64::MAX));
    let greatest = number(i64::MAX as u64);
    long(
        low,
        out.select(Class::Int, is_negative, number(1 << 63), greatest),
    )
}

/// In the order of a chain of carries.
fn natural_sum(out: &mut Builder, left: Long, right: Long) -> (Long, Word)
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        GivesChecked out.old out.new result
          λ regs. Halves.natural_sum (halves_in regs left) (halves_in regs right)
    }
    ensures exists { MakesLong out.old out.new result.0 × Has out.new result.1 }
{
    let low = out.whole(BinOp::Add, left.low, right.low);
    let carry = out.flag(is_less(U64, low, left.low));
    let sum = out.whole(BinOp::Add, left.high, right.high);
    let first = out.flag(is_less(U64, sum, left.high));
    let high = out.whole(BinOp::Add, sum, carry);
    let second = out.flag(is_less(U64, high, sum));
    (long(low, high), out.whole(BinOp::Or, first, second))
}

fn signed_sum(out: &mut Builder, left: Long, right: Long) -> (Long, Word)
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        GivesChecked out.old out.new result
          λ regs. Halves.signed_sum (halves_in regs left) (halves_in regs right)
    }
    ensures exists { MakesLong out.old out.new result.0 × Has out.new result.1 }
{
    let sum = long_add(out, left, right);
    let overflowed = differs_from_both(out, sum.high, left.high, right.high);
    (sum, out.flag(overflowed))
}

fn natural_difference(out: &mut Builder, left: Long, right: Long) -> (Long, Word)
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        GivesChecked out.old out.new result
          λ regs. Halves.natural_difference (halves_in regs left) (halves_in regs right)
    }
    ensures exists { MakesLong out.old out.new result.0 × Has out.new result.1 }
{
    let difference = long_sub(out, left, right);
    (
        difference,
        long_compare(out, Cond::Ult, Cond::Ult, left, right),
    )
}

fn signed_difference(out: &mut Builder, left: Long, right: Long) -> (Long, Word)
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        GivesChecked out.old out.new result
          λ regs. Halves.signed_difference (halves_in regs left) (halves_in regs right)
    }
    ensures exists { MakesLong out.old out.new result.0 × Has out.new result.1 }
{
    let difference = long_sub(out, left, right);
    let overflowed = differs_from_both(out, left.high, right.high, difference.high);
    (difference, out.flag(overflowed))
}

fn natural_product(out: &mut Builder, left: Long, right: Long) -> (Long, Word)
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        GivesChecked out.old out.new result
          λ regs. Halves.natural_product (halves_in regs left) (halves_in regs right)
    }
    ensures exists { MakesLong out.old out.new result.0 × Has out.new result.1 }
{
    let product = long_mul(out, left, right);
    let carried = high_product(out, false, left.low, right.low);
    let carry = out.flag(is_less(U64, product.high, carried));
    let spills = spills(out, left, right);
    (product, out.whole(BinOp::Or, spills, carry))
}

/// Whether a product with a high word passes 128 bits by itself.
fn spills(out: &mut Builder, left: Long, right: Long) -> Word
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        Gives out.old out.new result
          λ regs. Halves.spills (halves_in regs left) (halves_in regs right)
    }
    ensures exists { Makes out.old out.new result }
{
    let first = is_set(out, left.high);
    let second = is_set(out, right.high);
    let both = out.whole(BinOp::And, first, second);

    let by_left = high_product(out, false, left.high, right.low);
    let by_right = high_product(out, false, left.low, right.high);
    let third = is_set(out, by_left);
    let fourth = is_set(out, by_right);
    let either = out.whole(BinOp::Or, third, fourth);
    out.whole(BinOp::Or, both, either)
}

fn is_set(out: &mut Builder, value: Word) -> Word
    requires { Has out.old value }
    ensures value { Gives out.old out.new result λ regs. Halves.is_set (operand regs value) }
    ensures exists { Makes out.old out.new result }
{
    out.flag(test(Cond::Ne, Width::W64, value, number(0)))
}

/// The product of the magnitudes takes its sign. Unless it is 0, it fits if it then has that sign.
fn signed_product(out: &mut Builder, left: Long, right: Long) -> (Long, Word)
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        GivesChecked out.old out.new result
          λ regs. Halves.signed_product (halves_in regs left) (halves_in regs right)
    }
    ensures exists { MakesLong out.old out.new result.0 × Has out.new result.1 }
{
    let first = negated_by(out, left.high, left);
    let second = negated_by(out, right.high, right);
    let (size, is_large) = natural_product(out, first, second);
    let sign = out.whole(BinOp::Xor, left.high, right.high);
    let product = negated_by(out, sign, size);

    let turned = out.whole(BinOp::Xor, product.high, sign);
    let is_turned = out.flag(is_less(I64, turned, number(0)));
    let zero = long(number(0), number(0));
    let is_some = long_compare(out, Cond::Ne, Cond::Ne, size, zero);
    let misses = out.whole(BinOp::And, is_turned, is_some);
    (product, out.whole(BinOp::Or, is_large, misses))
}
