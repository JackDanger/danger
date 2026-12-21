//===-- X86ISelLowering.cpp - X86 DAG Lowering Implementation -------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Operators on the floats in a pair of words.

ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.mid.specs.Ops use bin };
ghost { use Rattle.o3_tracking.specs.Floats as OnFloats };
ghost { from Rattle.to_mid.specs.Internal.Existing use Grows, HasLong, Makes, MakesLong };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use Computes, GivesIn, floats_of, half_of };
ghost {
  from Rattle.to_mid.specs.Internal.Words.Floating use
    Blocks, Fuses, HasBoth, HasFloats, IsForFloats, IsInEach, IsInRegisters, Maps, SuitsFloats,
    UnlessNan, extreme, flag_in, float_width, fused_op, gives, has_unary, of_one, of_two, tests_one,
    tests_two
};
ghost { from Rattle.to_mid.specs.Internal.Words.Vectors use ShowsRecipe, Yields, in_each };
ghost { from Rattle.to_mid.specs.Internal.Words.Ways use FillsWords, IsPair };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleLemmas.Widths use bits as Widths_bits_ };
ghost { from RattleLemmas.Words use truncate as cut };

use super::Lanes;
use super::lanes::{Recipe, covers_binary};
use super::words::{blend, both, pair_at, suits, twice, units};
use crate::builder::{Builder, Word, number, word};
use crate::operator::float::{canonical_nan, sign_bit};
use crate::operator::long::Long;
use crate::scalar::Scalar;
use ids::Class;
use machine::{Float, FloatUn, Width};
use mid::{BinOp, BlockOp, Both, FloatCond, FloatOp, Inst, LaneOp};
use mir::{BinaryOp, Rounding, UnaryOp};

fn width_for(format: Float) -> Width
    ensures { result ≡ float_width format }
{
    match format {
        Float::F32 => Width::W32,
        Float::F64 => Width::W64,
    }
}

fn has_unary(op: UnaryOp) -> bool
    ensures { result ≡ has_unary op }
{
    match op {
        UnaryOp::ToWhole(_, Rounding::TiesAway) => false,
        UnaryOp::Neg
        | UnaryOp::Abs(_)
        | UnaryOp::IsNan
        | UnaryOp::Canonical
        | UnaryOp::Sqrt(_)
        | UnaryOp::ToWhole(..) => true,
        _ => false,
    }
}

fn tests_one(op: UnaryOp) -> bool
    ensures { result ≡ tests_one op }
{
    matches!(op, UnaryOp::IsNan)
}

fn tests_two(op: BinaryOp) -> bool
    ensures { result ≡ tests_two op }
{
    matches!(
        op,
        BinaryOp::Eq | BinaryOp::Ne | BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge
    )
}

pub(super) fn is_for_floats(recipe: Recipe, made: Lanes, is_test: bool) -> bool
    requires { made.count ≤ 64 }
    ensures { IsTrue result → IsForFloats made recipe is_test × FillsWords made }
{
    match recipe {
        Recipe::Unary(op, Scalar::Float(format), source) => {
            has_unary(op)
                && tests_one(op) == is_test
                && width_for(format) == made.width
                && suits(source, made)
        }
        Recipe::Binary(op, Scalar::Float(format), left, right) => {
            covers_binary(Scalar::Float(format), op)
                && tests_two(op) == is_test
                && width_for(format) == made.width
                && suits(left, made)
                && suits(right, made)
        }
        Recipe::MulAdd(format, left, right, term) => {
            !is_test
                && width_for(format) == made.width
                && suits(left, made)
                && suits(right, made)
                && suits(term, made)
        }
        _ => false,
    }
}

/// The words `index` and `index + 1`.
pub(super) fn in_pair(out: &mut Builder, recipe: Recipe, made: Lanes, index: u32) -> Long
    requires { HasFloats out.old recipe × (index < 64) }
    ensures value {
        SuitsFloats made recipe × FillsWords made
        → Yields out.old out.new
            (λ world regs. ShowsRecipe world regs recipe)
            λ world regs it.
              IsPair regs made.width made.count index
                (in_each (gives (floats_of world) recipe) it)
                result
    }
    ensures exists { MakesLong out.old out.new result }
{
    match recipe {
        Recipe::Unary(op, Scalar::Float(format), source) => {
            let own = pair_at(out, source, index);
            unary(out, op, format, own)
        }
        Recipe::Binary(op, Scalar::Float(format), left, right) => {
            let first = pair_at(out, left, index);
            let second = pair_at(out, right, index);
            binary(out, op, format, first, second)
        }
        Recipe::MulAdd(format, left, right, term) => {
            let a = pair_at(out, left, index);
            let b = pair_at(out, right, index);
            let c = pair_at(out, term, index);
            mul_add(out, format, a, b, c)
        }
        _ => unreachable!(),
    }
}

fn unary(out: &mut Builder, op: UnaryOp, format: Float, own: Long) -> Long
    requires { HasLong out.old own × (has_unary op ≡ true) }
    ensures value {
        Maps out.old out.new format (λ floats x _. of_one format floats op x) own own result
    }
    ensures exists { MakesLong out.old out.new result }
{
    match op {
        // The sum carries nothing into the lane, so only the sign changes.
        UnaryOp::Neg => with_number(out, BinOp::Add, format, own, sign_bit(format)),
        UnaryOp::Abs(_) => with_number(out, BinOp::And, format, own, sign_bit(format) - 1),
        UnaryOp::IsNan => test(out, FloatCond::Ne, format, own, own),
        UnaryOp::Canonical => {
            let nans = in_each(format, canonical_nan(format));
            unless_nan(out, format, own, own, nans)
        }
        UnaryOp::Sqrt(_) => function(out, FloatUn::Sqrt, format, own),
        UnaryOp::ToWhole(_, Rounding::TowardZero) => function(out, FloatUn::Trunc, format, own),
        UnaryOp::ToWhole(_, Rounding::TowardNegative) => function(out, FloatUn::Floor, format, own),
        UnaryOp::ToWhole(_, Rounding::TowardPositive) => function(out, FloatUn::Ceil, format, own),
        UnaryOp::ToWhole(_, Rounding::TiesEven) => function(out, FloatUn::RoundEven, format, own),
        _ => unreachable!(),
    }
}

fn binary(out: &mut Builder, op: BinaryOp, format: Float, left: Long, right: Long) -> Long
    requires { HasLong out.old left × HasLong out.old right × (OnFloats.covers_binary op ≡ true) }
    ensures value {
        Maps out.old out.new format (λ floats. of_two format floats op) left right result
    }
    ensures exists { MakesLong out.old out.new result }
{
    match op {
        BinaryOp::Add(_) => arithmetic(out, FloatOp::Add, format, left, right),
        BinaryOp::Sub(_) => arithmetic(out, FloatOp::Sub, format, left, right),
        BinaryOp::Mul(_) => arithmetic(out, FloatOp::Mul, format, left, right),
        BinaryOp::Div(_) => arithmetic(out, FloatOp::Div, format, left, right),
        BinaryOp::Min(_) => extreme(out, false, format, left, right),
        BinaryOp::Max(_) => extreme(out, true, format, left, right),
        BinaryOp::Eq => test(out, FloatCond::Eq, format, left, right),
        BinaryOp::Ne => test(out, FloatCond::Ne, format, left, right),
        BinaryOp::Lt => test(out, FloatCond::Lt, format, left, right),
        BinaryOp::Le => test(out, FloatCond::Le, format, left, right),
        BinaryOp::Gt => test(out, FloatCond::Lt, format, right, left),
        BinaryOp::Ge => test(out, FloatCond::Le, format, right, left),
        _ => unreachable!(),
    }
}

fn mul_add(out: &mut Builder, format: Float, left: Long, right: Long, term: Long) -> Long
    requires { HasLong out.old left × HasLong out.old right × HasLong out.old term }
    ensures value { Fuses out.old out.new format left right term result }
    ensures exists { MakesLong out.old out.new result }
{
    block(out, fused_op(format), left, right, term)
}

fn fused_op(format: Float) -> BlockOp
    ensures { result ≡ fused_op format }
{
    match format {
        Float::F32 => BlockOp::FusedSingles,
        Float::F64 => BlockOp::FusedDoubles,
    }
}

/// The two lines stand side by side and read the same registers, so selection joins them.
fn block(out: &mut Builder, op: BlockOp, first: Long, second: Long, third: Long) -> Long
    requires { HasLong out.old first × HasLong out.old second × HasLong out.old third }
    ensures value { Blocks out.old out.new op first second third result }
    ensures exists { MakesLong out.old out.new result }
{
    let a = in_registers(out, first);
    let b = in_registers(out, second);
    let c = in_registers(out, third);
    let low = half(out, op, false, a, b, c);
    let high = half(out, op, true, a, b, c);
    Long { low, high }
}

fn in_registers(out: &mut Builder, own: Long) -> Both
    requires { HasLong out.old own }
    ensures value { Computes out.old out.new (λ _. true) (IsInRegisters own result) }
    ensures exists { Grows out.old out.new × HasBoth out.new result }
{
    let low = out.register(Class::Float, own.low);
    let high = out.register(Class::Float, own.high);
    Both { low, high }
}

fn half(out: &mut Builder, op: BlockOp, high: bool, a: Both, b: Both, c: Both) -> Word
    requires { HasBoth out.old a × HasBoth out.old b × HasBoth out.old c }
    ensures value {
        GivesIn out.old out.new result (λ _ _. true) λ world regs. half_of world regs op high a b c
    }
    ensures exists { Makes out.old out.new result }
{
    let dst = out.next_register();
    word(out.define(
        Class::Float,
        Inst::Block {
            op,
            high,
            dst,
            a,
            b,
            c,
        },
    ))
}

fn arithmetic(out: &mut Builder, op: FloatOp, format: Float, left: Long, right: Long) -> Long
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        Maps out.old out.new format
          (λ floats. OnFloats.arithmetic floats format op)
          left right result
    }
    ensures exists { MakesLong out.old out.new result }
{
    both(out, LaneOp::Float { op }, width_for(format), left, right)
}

fn function(out: &mut Builder, op: FloatUn, format: Float, own: Long) -> Long
    requires { HasLong out.old own }
    ensures value {
        Maps out.old out.new format
          (λ floats x _. OnFloats.function floats format op x)
          own own result
    }
    ensures exists { MakesLong out.old out.new result }
{
    arithmetic(out, FloatOp::Of { op }, format, own, own)
}

fn test(out: &mut Builder, cond: FloatCond, format: Float, left: Long, right: Long) -> Long
    requires { HasLong out.old left × HasLong out.old right }
    ensures value { Maps out.old out.new format (λ _. flag_in format cond) left right result }
    ensures exists { MakesLong out.old out.new result }
{
    both(
        out,
        LaneOp::FloatTest { cond },
        width_for(format),
        left,
        right,
    )
}

fn in_each(format: Float, bits: u64) -> Long
    ensures { IsInEach format bits result }
{
    twice(number(bits.wrapping_mul(units(width_for(format)))))
}

fn with_number(out: &mut Builder, op: BinOp, format: Float, own: Long, bits: u64) -> Long
    requires { HasLong out.old own × (bits < 2 ^ Widths_bits_ (width (float_width format))) }
    ensures value {
        let w = width (float_width format) in
        Maps out.old out.new format (λ _ x _. cut w (bin op w x bits)) own own result
    }
    ensures exists { MakesLong out.old out.new result }
{
    both(
        out,
        LaneOp::Each { op },
        width_for(format),
        own,
        in_each(format, bits),
    )
}

/// The right one if the left is a NaN.
fn extreme(out: &mut Builder, greater: bool, format: Float, left: Long, right: Long) -> Long
    requires { HasLong out.old left × HasLong out.old right }
    ensures value { Maps out.old out.new format (λ _. extreme format greater) left right result }
    ensures exists { MakesLong out.old out.new result }
{
    let picked = both(
        out,
        LaneOp::FloatChoose { greater },
        width_for(format),
        right,
        left,
    );
    unless_nan(out, format, left, picked, right)
}

fn unless_nan(out: &mut Builder, format: Float, tested: Long, usual: Long, on_nan: Long) -> Long
    requires { HasLong out.old tested × HasLong out.old usual × HasLong out.old on_nan }
    ensures value { UnlessNan out.old out.new format tested usual on_nan result }
    ensures exists { MakesLong out.old out.new result }
{
    let are_numbers = test(out, FloatCond::Le, format, tested, tested);
    blend(out, width_for(format), are_numbers, usual, on_nan)
}
