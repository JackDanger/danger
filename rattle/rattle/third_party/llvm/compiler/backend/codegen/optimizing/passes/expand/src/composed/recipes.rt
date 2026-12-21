//===-- TargetLowering.cpp - Implement the TargetLowering class -----------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Which operations are composed, and of what.

ghost { from Rattle.expand.specs.Composed use AreAlike, IsRecipe, Makes, Suits, top_of_each };
ghost {
  from Rattle.expand.types use
    composed-recipes-Recipe as Recipe, composed-steps-Source as ASource,
    composed-steps-Step as AStep
};
ghost { from Rattle.machine.types use Width as AWidth };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.types use Cond, LaneOp, Operand };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::composed::narrowing;
use crate::composed::steps::Source::{Lhs, Rhs};
use crate::composed::steps::{self, Lines, Sides, Source, Step};
use machine::Width;
use machine::Width::{W16, W32, W64};
use mid::{BinOp, Cond, Func, LaneOp, LaneSet, VectorOp};
use mid_func::lanes::{has, units};
use mid_func::operand::{imm, same};
use support::word;

#[derive(Clone, Copy)]
pub enum Recipe {
    /// The test with its operands swapped.
    Swapped { cond: Cond },
    /// The opposite test, with all bits changed.
    Opposite { cond: Cond },
    /// An unsigned order is the signed one, once the top bits are changed.
    Biased,
    /// A mask keeps lanes of one word, and leaves those of the other.
    Blended { cond: Cond },
    ByteProducts,
    WordProducts,
    BytesLeft,
    BytesRight,
    /// A negative lane is shifted with all its bits changed.
    SignedShift,
    /// A sum that wraps is below its operand.
    ClampedSum,
    ClampedDifference,
    SignedSum,
    SignedDifference,
    Narrowed { bits: u64 },
}

const AND: LaneOp = LaneOp::Each { op: BinOp::And };

const OR: LaneOp = LaneOp::Each { op: BinOp::Or };

const XOR: LaneOp = LaneOp::Each { op: BinOp::Xor };

const ADD: LaneOp = LaneOp::Each { op: BinOp::Add };

const SUB: LaneOp = LaneOp::Each { op: BinOp::Sub };

const MUL: LaneOp = LaneOp::Each { op: BinOp::Mul };

const AND_NOT: LaneOp = LaneOp::Vector {
    op: VectorOp::AndNot,
};

const SHL: LaneOp = LaneOp::Vector { op: VectorOp::Shl };

const SHR: LaneOp = LaneOp::Vector { op: VectorOp::Shr };

const MUL_WIDE: LaneOp = LaneOp::Vector {
    op: VectorOp::MulWide,
};

const GREATER: LaneOp = LaneOp::Test { cond: Cond::Sgt };

const ABOVE: LaneOp = LaneOp::Test { cond: Cond::Ugt };

const ZERO: Source = Source::Number { bits: 0 };

const LOW_BYTES: u64 = 0x00FF_00FF_00FF_00FF;

const HIGH_BYTES: u64 = 0xFF00_FF00_FF00_FF00;

const LOW_HALVES: u64 = 0x0000_FFFF_0000_FFFF;

/// A test leads in at most three rounds to `Eq`, `Sgt` or a `Uge` that the machine has.
fn of_test(set: &LaneSet, cond: Cond, w: Width) -> Option<Recipe>
    ensures { IsRecipe (LaneOp.Test cond) w result }
{
    let has_at_least = has(set, LaneOp::Test { cond: Cond::Uge }, w);
    match cond {
        Cond::Eq | Cond::Sgt => None,
        Cond::Ne => Some(Recipe::Opposite { cond: Cond::Eq }),
        Cond::Slt => Some(Recipe::Swapped { cond: Cond::Sgt }),
        Cond::Sle => Some(Recipe::Opposite { cond: Cond::Sgt }),
        Cond::Sge => Some(Recipe::Opposite { cond: Cond::Slt }),
        Cond::Ugt => Some(Recipe::Biased),
        Cond::Ult => Some(Recipe::Swapped { cond: Cond::Ugt }),
        Cond::Ule if has_at_least => Some(Recipe::Swapped { cond: Cond::Uge }),
        Cond::Ule => Some(Recipe::Opposite { cond: Cond::Ugt }),
        Cond::Uge => Some(Recipe::Opposite { cond: Cond::Ult }),
    }
}

fn of_vector(op: VectorOp, w: Width) -> Option<Recipe>
    ensures { IsRecipe (LaneOp.Vector op) w result }
{
    match (op, w) {
        (VectorOp::Shl, Width::W8) => Some(Recipe::BytesLeft),
        (VectorOp::Shr, Width::W8) => Some(Recipe::BytesRight),
        (VectorOp::Sar, _) => Some(Recipe::SignedShift),
        (VectorOp::AddClamped, _) => Some(Recipe::ClampedSum),
        (VectorOp::SubClamped, _) => Some(Recipe::ClampedDifference),
        (VectorOp::AddClampedSigned, _) => Some(Recipe::SignedSum),
        (VectorOp::SubClampedSigned, _) => Some(Recipe::SignedDifference),
        (VectorOp::Narrow, Width::W8) => Some(Recipe::Narrowed { bits: LOW_BYTES }),
        (VectorOp::Narrow, Width::W16) => Some(Recipe::Narrowed { bits: LOW_HALVES }),
        _ => None,
    }
}

/// How to compose the operation, if the machine lacks it.
pub fn recipe_for(set: &LaneSet, op: LaneOp, w: Width) -> Option<Recipe>
    ensures { IsRecipe op w result }
{
    if has(set, op, w) {
        return None;
    }
    match (op, w) {
        (LaneOp::Test { cond }, _) => of_test(set, cond, w),
        (LaneOp::Choose { cond }, _) => Some(Recipe::Blended { cond }),
        (LaneOp::Vector { op }, _) => of_vector(op, w),
        (LaneOp::Each { op: BinOp::Mul }, Width::W8) => Some(Recipe::ByteProducts),
        (LaneOp::Each { op: BinOp::Mul }, Width::W64) => Some(Recipe::WordProducts),
        _ => None,
    }
}

fn step(op: LaneOp, w: Width, lhs: Source, rhs: Source) -> Step
    ensures { result ≡ AStep.Apply op w lhs rhs }
{
    Step::Apply { op, w, lhs, rhs }
}

fn hold(bits: u64) -> Step
    ensures { result ≡ AStep.Hold bits }
{
    Step::Hold { bits }
}

fn made(step: u32) -> Source
    ensures { result ≡ ASource.Made step }
{
    Source::Made { step }
}

fn number(bits: u64) -> Source
    ensures { result ≡ ASource.Number bits }
{
    Source::Number { bits }
}

fn top_bits(w: Width) -> u64
    ensures { result ≡ top_of_each w }
{
    units(w) << (word::bits(w) - 1)
}

/// Gives what each line computes.
pub fn write(out: &mut Func, recipe: Recipe, lines: &Lines) -> Sides
    requires { Sized out.old × AreAlike lines.now × Suits recipe lines.now.low.op lines.now.low.w }
    ensures { Sized out.new × Makes out.old out.new lines.now result }
{
    match recipe {
        Recipe::Swapped { cond } => swapped(out, lines, cond),
        Recipe::Opposite { cond } => opposite(out, lines, cond),
        Recipe::Biased => biased(out, lines),
        Recipe::Blended { cond } => blended(out, lines, cond),
        Recipe::ByteProducts => byte_products(out, lines),
        Recipe::WordProducts => word_products(out, lines),
        Recipe::BytesLeft => bytes_left(out, lines),
        Recipe::BytesRight => bytes_right(out, lines),
        Recipe::SignedShift => signed_shift(out, lines),
        Recipe::ClampedSum => clamped_sum(out, lines),
        Recipe::ClampedDifference => clamped_difference(out, lines),
        Recipe::SignedSum => signed_sum(out, lines),
        Recipe::SignedDifference => signed_difference(out, lines),
        Recipe::Narrowed { bits } => narrowing::write(out, lines, bits),
    }
}

fn swapped(out: &mut Func, lines: &Lines, cond: Cond) -> Sides
    requires {
        Sized out.old
        × AreAlike lines.now
        × Suits (Recipe.Swapped cond) lines.now.low.op lines.now.low.w
    }
    ensures { Sized out.new × Makes out.old out.new lines.now result }
{
    let w = lines.low.w;
    let steps = [step(LaneOp::Test { cond }, w, Rhs, Lhs)];
    steps::write(out, lines, &steps)
}

fn opposite(out: &mut Func, lines: &Lines, cond: Cond) -> Sides
    requires {
        Sized out.old
        × AreAlike lines.now
        × Suits (Recipe.Opposite cond) lines.now.low.op lines.now.low.w
    }
    ensures { Sized out.new × Makes out.old out.new lines.now result }
{
    let w = lines.low.w;
    let steps = [
        step(LaneOp::Test { cond }, w, Lhs, Rhs),
        hold(u64::MAX),
        step(XOR, W64, made(0), made(1)),
    ];
    steps::write(out, lines, &steps)
}

fn biased(out: &mut Func, lines: &Lines) -> Sides
    requires {
        Sized out.old × AreAlike lines.now × Suits Recipe.Biased lines.now.low.op lines.now.low.w
    }
    ensures { Sized out.new × Makes out.old out.new lines.now result }
{
    let w = lines.low.w;
    let most = imm(u64::MAX - top_bits(w));
    if same(lines.low.rhs, most) && same(lines.high.rhs, most) {
        return negative(out, lines);
    }

    let steps = [
        hold(top_bits(w)),
        step(XOR, W64, Lhs, made(0)),
        step(XOR, W64, Rhs, made(0)),
        step(GREATER, w, made(1), made(2)),
    ];
    steps::write(out, lines, &steps)
}

/// Above the greatest signed number are the lanes whose top bit is set.
fn negative(out: &mut Func, lines: &Lines) -> Sides
    requires {
        Sized out.old
        × (lines.now.low.op ≡ LaneOp.Test Cond.Ugt)
        × (lines.now.low.rhs ≡ Operand.Imm (2 ^ 64 - 1 - top_of_each lines.now.low.w))
        × (lines.now.high.rhs ≡ Operand.Imm (2 ^ 64 - 1 - top_of_each lines.now.low.w))
    }
    ensures { Sized out.new × Makes out.old out.new lines.now result }
{
    let steps = [step(GREATER, lines.low.w, ZERO, Lhs)];
    steps::write(out, lines, &steps)
}

fn blended(out: &mut Func, lines: &Lines, cond: Cond) -> Sides
    requires {
        Sized out.old
        × AreAlike lines.now
        × Suits (Recipe.Blended cond) lines.now.low.op lines.now.low.w
    }
    ensures { Sized out.new × Makes out.old out.new lines.now result }
{
    let w = lines.low.w;
    let steps = [
        step(LaneOp::Test { cond }, w, Lhs, Rhs),
        step(AND, W64, made(0), Lhs),
        step(AND_NOT, W64, made(0), Rhs),
        step(OR, W64, made(1), made(2)),
    ];
    steps::write(out, lines, &steps)
}

/// The even bytes are the low halves of products of 16 bits, and the odd ones the high halves.
fn byte_products(out: &mut Func, lines: &Lines) -> Sides
    requires {
        Sized out.old
        × AreAlike lines.now
        × Suits Recipe.ByteProducts lines.now.low.op lines.now.low.w
    }
    ensures { Sized out.new × Makes out.old out.new lines.now result }
{
    let steps = [
        hold(LOW_BYTES),
        step(MUL, W16, Lhs, Rhs),
        step(AND, W64, made(1), made(0)),
        step(SHR, W16, Lhs, number(8)),
        step(AND_NOT, W64, made(0), Rhs),
        step(MUL, W16, made(3), made(4)),
        step(OR, W64, made(2), made(5)),
    ];
    steps::write(out, lines, &steps)
}

/// The product of the high halves lies above 64 bits.
fn word_products(out: &mut Func, lines: &Lines) -> Sides
    requires {
        Sized out.old
        × AreAlike lines.now
        × Suits Recipe.WordProducts lines.now.low.op lines.now.low.w
    }
    ensures { Sized out.new × Makes out.old out.new lines.now result }
{
    let steps = [
        step(MUL_WIDE, W32, Lhs, Rhs),
        step(SHR, W64, Lhs, number(32)),
        step(SHR, W64, Rhs, number(32)),
        step(MUL_WIDE, W32, made(1), Rhs),
        step(MUL_WIDE, W32, Lhs, made(2)),
        step(ADD, W64, made(3), made(4)),
        step(SHL, W64, made(5), number(32)),
        step(ADD, W64, made(0), made(6)),
    ];
    steps::write(out, lines, &steps)
}

/// A mask drops the bits that cross into the next byte. It depends only on the count.
fn bytes_left(out: &mut Func, lines: &Lines) -> Sides
    requires {
        Sized out.old × AreAlike lines.now × Suits Recipe.BytesLeft lines.now.low.op lines.now.low.w
    }
    ensures { Sized out.new × Makes out.old out.new lines.now result }
{
    let steps = [
        hold(HIGH_BYTES),
        step(SHL, W16, made(0), Rhs),
        step(SHR, W16, made(1), number(8)),
        step(OR, W64, made(1), made(2)),
        step(SHL, W16, Lhs, Rhs),
        step(AND, W64, made(4), made(3)),
    ];
    steps::write(out, lines, &steps)
}

fn bytes_right(out: &mut Func, lines: &Lines) -> Sides
    requires {
        Sized out.old
        × AreAlike lines.now
        × Suits Recipe.BytesRight lines.now.low.op lines.now.low.w
    }
    ensures { Sized out.new × Makes out.old out.new lines.now result }
{
    let steps = [
        hold(LOW_BYTES),
        step(SHR, W16, made(0), Rhs),
        step(SHL, W16, made(1), number(8)),
        step(OR, W64, made(1), made(2)),
        step(SHR, W16, Lhs, Rhs),
        step(AND, W64, made(4), made(3)),
    ];
    steps::write(out, lines, &steps)
}

/// Whether both lines shift a word down by all but one of its bits.
fn leaves_signs(lines: &Lines) -> bool
    ensures {
        T result
        → (lines.now.low.w ≡ AWidth.W64)
          × (lines.now.low.rhs ≡ Operand.Imm 63)
          × (lines.now.high.rhs ≡ Operand.Imm 63)
    }
{
    if lines.low.w != W64 || !same(lines.low.rhs, imm(63)) {
        return false;
    }
    same(lines.high.rhs, imm(63))
}

fn signed_shift(out: &mut Func, lines: &Lines) -> Sides
    requires {
        Sized out.old
        × AreAlike lines.now
        × Suits Recipe.SignedShift lines.now.low.op lines.now.low.w
    }
    ensures { Sized out.new × Makes out.old out.new lines.now result }
{
    let w = lines.low.w;
    if leaves_signs(lines) {
        return steps::write(out, lines, &[step(GREATER, W64, ZERO, Lhs)]);
    }
    let steps = [
        step(GREATER, w, ZERO, Lhs),
        step(XOR, W64, Lhs, made(0)),
        step(SHR, w, made(1), Rhs),
        step(XOR, W64, made(2), made(0)),
    ];
    steps::write(out, lines, &steps)
}

fn clamped_sum(out: &mut Func, lines: &Lines) -> Sides
    requires {
        Sized out.old
        × AreAlike lines.now
        × Suits Recipe.ClampedSum lines.now.low.op lines.now.low.w
    }
    ensures { Sized out.new × Makes out.old out.new lines.now result }
{
    let w = lines.low.w;
    let steps = [
        step(ADD, w, Lhs, Rhs),
        step(ABOVE, w, Lhs, made(0)),
        step(OR, W64, made(0), made(1)),
    ];
    steps::write(out, lines, &steps)
}

fn clamped_difference(out: &mut Func, lines: &Lines) -> Sides
    requires {
        Sized out.old
        × AreAlike lines.now
        × Suits Recipe.ClampedDifference lines.now.low.op lines.now.low.w
    }
    ensures { Sized out.new × Makes out.old out.new lines.now result }
{
    let w = lines.low.w;
    let steps = [
        step(SUB, w, Lhs, Rhs),
        step(ABOVE, w, Rhs, Lhs),
        step(AND_NOT, W64, made(1), made(0)),
    ];
    steps::write(out, lines, &steps)
}

/// The sum is below `lhs` just when `rhs` is negative, unless it wraps.
fn signed_sum(out: &mut Func, lines: &Lines) -> Sides
    requires {
        Sized out.old × AreAlike lines.now × Suits Recipe.SignedSum lines.now.low.op lines.now.low.w
    }
    ensures { Sized out.new × Makes out.old out.new lines.now result }
{
    let w = lines.low.w;
    let steps = [
        step(ADD, w, Lhs, Rhs),
        step(GREATER, w, Lhs, made(0)),
        step(GREATER, w, ZERO, Rhs),
        step(XOR, W64, made(1), made(2)),
        hold(u64::MAX - top_bits(w)),
        step(XOR, W64, made(2), made(4)),
        step(AND, W64, made(3), made(5)),
        step(AND_NOT, W64, made(3), made(0)),
        step(OR, W64, made(6), made(7)),
    ];
    steps::write(out, lines, &steps)
}

/// The difference is above `lhs` just when `rhs` is negative, unless it wraps.
fn signed_difference(out: &mut Func, lines: &Lines) -> Sides
    requires {
        Sized out.old
        × AreAlike lines.now
        × Suits Recipe.SignedDifference lines.now.low.op lines.now.low.w
    }
    ensures { Sized out.new × Makes out.old out.new lines.now result }
{
    let w = lines.low.w;
    let steps = [
        step(SUB, w, Lhs, Rhs),
        step(GREATER, w, made(0), Lhs),
        step(GREATER, w, ZERO, Rhs),
        step(XOR, W64, made(1), made(2)),
        hold(top_bits(w)),
        step(XOR, W64, made(2), made(4)),
        step(AND, W64, made(3), made(5)),
        step(AND_NOT, W64, made(3), made(0)),
        step(OR, W64, made(6), made(7)),
    ];
    steps::write(out, lines, &steps)
}
