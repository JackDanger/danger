//===-- X86ISelLowering.cpp - X86 DAG Lowering Implementation -------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Operators on floats.

ghost { use Rattle.mid.specs.Meaning as Mid };
ghost { from Rattle.mid.specs.Meaning use operand };
ghost { use Rattle.o3_tracking.specs.Floats };
ghost { from Rattle.to_mid.specs.Internal.Assigning use Declines };
ghost { from Rattle.to_mid.specs.Internal.Existing use Has, HasTest, Makes, MakesTest };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use Computes, Gives, GivesIn, floats_of };
ghost { from Rattle.to_mid.specs.Internal.Words.Scalars use is_for_floats };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleLemmas.Widths use of_bool as bool_byte };

use crate::Declined;
use crate::builder::{Builder, Word, number, word};
use ids::Class;
use machine::{Float, FloatUn};
use mid::{BinOp, FloatCond, FloatOp, Inst, Test, ThreeOp};
use mir::{BinaryOp, Rounding, UnaryOp};

pub fn sign_bit(format: Float) -> u64
    ensures { result ≡ Floats.sign_bit format }
{
    match format {
        Float::F32 => 0x8000_0000,
        Float::F64 => 0x8000_0000_0000_0000,
    }
}

pub(crate) fn canonical_nan(format: Float) -> u64
    ensures { result ≡ Floats.canonical_nan format }
{
    match format {
        Float::F32 => 0x7FC0_0000,
        Float::F64 => 0x7FF8_0000_0000_0000,
    }
}

pub fn power_of_two(format: Float, exponent: u64) -> u64
    requires { exponent ≤ 64 }
    ensures { result ≡ Floats.power_of_two format exponent }
{
    match format {
        Float::F32 => (exponent + 127) << 23,
        Float::F64 => (exponent + 1023) << 52,
    }
}

/// The largest number below one half.
fn almost_half(format: Float) -> u64
    ensures { result ≡ Floats.almost_half format }
{
    match format {
        Float::F32 => 0x3EFF_FFFF,
        Float::F64 => 0x3FDF_FFFF_FFFF_FFFF,
    }
}

pub(crate) fn float_binary(
    out: &mut Builder,
    op: BinaryOp,
    format: Float,
    left: Word,
    right: Word,
) -> Word
    requires { Has out.old left × Has out.old right }
    ensures value {
        Floats.covers_binary op ≡ true
        → GivesIn out.old out.new result
            (λ world regs. Floats.can_operate (floats_of world) format op (operand regs left))
            λ world regs.
              Floats.operate (floats_of world) format op (operand regs left) (operand regs right)
    }
    ensures declined { Floats.covers_binary op ≡ false → Declines out.old out.new }
    ensures exists { Makes out.old out.new result }
{
    match op {
        BinaryOp::Add(_) => float_arithmetic(out, FloatOp::Add, format, left, right),
        BinaryOp::Sub(_) => float_arithmetic(out, FloatOp::Sub, format, left, right),
        BinaryOp::Mul(_) => float_arithmetic(out, FloatOp::Mul, format, left, right),
        BinaryOp::Div(_) => float_arithmetic(out, FloatOp::Div, format, left, right),
        BinaryOp::Min(_) => {
            let takes_right = float_test(out, FloatCond::Lt, format, right, left);
            pick(out, takes_right, format, left, right)
        }
        BinaryOp::Max(_) => {
            let takes_right = float_test(out, FloatCond::Lt, format, left, right);
            pick(out, takes_right, format, left, right)
        }

        BinaryOp::Eq => float_compare(out, FloatCond::Eq, format, left, right),
        BinaryOp::Ne => float_compare(out, FloatCond::Ne, format, left, right),
        BinaryOp::Lt => float_compare(out, FloatCond::Lt, format, left, right),
        BinaryOp::Le => float_compare(out, FloatCond::Le, format, left, right),
        BinaryOp::Gt => float_compare(out, FloatCond::Lt, format, right, left),
        BinaryOp::Ge => float_compare(out, FloatCond::Le, format, right, left),
        _ => out.decline(Declined::Operator),
    }
}

/// How many lines back a number is looked for.
const NEAR: usize = 64;

/// The number that the block's last lines gave the word. Lines of other kinds write new registers.
fn known_number(out: &Builder, value: Word) -> Option<u64> {
    let own = match value {
        Word::Imm { bits } => return Some(bits),
        Word::Reg { reg } => reg,
    };
    for &line in out.pending.iter().rev().take(NEAR) {
        match line {
            Inst::Move {
                dst,
                src: Word::Imm { bits },
            } if dst.id == own.id => return Some(bits),
            Inst::Move { dst, .. }
            | Inst::Load { dst, .. }
            | Inst::Lea { dst, .. }
            | Inst::Zext { dst, .. }
            | Inst::Havoc { dst }
                if dst.id == own.id => return None,
            Inst::Call { .. } => return None,
            _ => {}
        }
    }
    None
}

fn is_nan(format: Float, bits: u64) -> bool {
    let infinity = match format {
        Float::F32 => 0x7F80_0000,
        Float::F64 => 0x7FF0_0000_0000_0000,
    };
    bits & !sign_bit(format) > infinity
}

/// Whether the operands should change places, since only the second may come from memory, where
/// numbers lie. Of two NaNs the processor gives the first, so a NaN stays where it is.
pub(crate) fn is_better_turned(
    out: &Builder,
    op: BinaryOp,
    format: Float,
    left: Word,
    right: Word,
) -> bool
    ensures { IsTrue result → Floats.commutes op ≡ true }
{
    match op {
        BinaryOp::Add(_) | BinaryOp::Mul(_) => match known_number(out, left) {
            Some(bits) => !is_nan(format, bits) && known_number(out, right).is_none(),
            None => false,
        },
        _ => false,
    }
}

pub(crate) fn float_unary(out: &mut Builder, op: UnaryOp, format: Float, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        is_for_floats op ≡ true
        → GivesIn out.old out.new result
            (λ world regs. Floats.can_apply (floats_of world) format op (operand regs value))
            λ world regs. Floats.apply (floats_of world) format op (operand regs value)
    }
    ensures declined { is_for_floats op ≡ false → Declines out.old out.new }
    ensures exists { Makes out.old out.new result }
{
    match op {
        UnaryOp::Neg => {
            let src = out.register(Class::Float, value);
            let dst = out.next_register();
            word(out.define(
                Class::Float,
                Inst::FloatNeg {
                    f: format,
                    dst,
                    src,
                },
            ))
        }
        UnaryOp::Abs(_) => magnitude(out, format, value),
        UnaryOp::IsNan => float_compare(out, FloatCond::Ne, format, value, value),
        UnaryOp::Canonical => unless_nan(out, format, value, value, number(canonical_nan(format))),
        UnaryOp::Sqrt(_) => float_function(out, FloatUn::Sqrt, format, value),
        UnaryOp::ToWhole(_, rounding) => round(out, rounding, format, value),
        _ => out.decline(Declined::IllTyped),
    }
}

fn float_function(out: &mut Builder, op: FloatUn, format: Float, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        GivesIn out.old out.new result
          (λ world regs. Floats.is_clean format (operand regs value))
          λ world regs. Floats.function (floats_of world) format op (operand regs value)
    }
    ensures exists { Makes out.old out.new result }
{
    float_arithmetic(out, FloatOp::Of { op }, format, value, value)
}

fn round(out: &mut Builder, rounding: Rounding, format: Float, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        GivesIn out.old out.new result
          (λ world regs. Floats.can_round (floats_of world) format rounding (operand regs value))
          λ world regs. Floats.round (floats_of world) format rounding (operand regs value)
    }
    ensures exists { Makes out.old out.new result }
{
    match rounding {
        Rounding::TowardZero => float_function(out, FloatUn::Trunc, format, value),
        Rounding::TowardNegative => float_function(out, FloatUn::Floor, format, value),
        Rounding::TowardPositive => float_function(out, FloatUn::Ceil, format, value),
        Rounding::TiesEven => float_function(out, FloatUn::RoundEven, format, value),

        // x86 lacks this one, so move almost a half away from zero and then truncate.
        Rounding::TiesAway => {
            let step = copy_sign(out, format, number(almost_half(format)), format, value);
            let moved = float_arithmetic(out, FloatOp::Add, format, value, step);
            float_function(out, FloatUn::Trunc, format, moved)
        }
    }
}

pub(crate) fn mul_add(
    out: &mut Builder,
    format: Float,
    first: Word,
    second: Word,
    third: Word,
) -> Word
    requires { Has out.old first × Has out.old second × Has out.old third }
    ensures value {
        GivesIn out.old out.new result
          (λ world regs. Floats.is_clean format (operand regs third))
          λ world regs.
            Floats.mul_add
              (floats_of world)
              format
              (operand regs first)
              (operand regs second)
              (operand regs third)
    }
    ensures exists { Makes out.old out.new result }
{
    let a = out.register(Class::Float, first);
    let b = out.register(Class::Float, second);
    let c = out.register(Class::Float, third);
    let dst = out.next_register();
    word(out.define(
        Class::Float,
        Inst::Three {
            op: ThreeOp::Fma { f: format },
            dst,
            a,
            b,
            c,
        },
    ))
}

/// The sign comes from a float that may have the other format.
pub(crate) fn copy_sign(
    out: &mut Builder,
    format: Float,
    value: Word,
    sign_format: Float,
    sign: Word,
) -> Word
    requires { Has out.old value × Has out.old sign }
    ensures value {
        Gives out.old out.new result
          λ regs. Floats.copy_sign format (operand regs value) sign_format (operand regs sign)
    }
    ensures exists { Makes out.old out.new result }
{
    let aligned = align_sign(out, format, sign_format, sign);
    let magnitude = magnitude(out, format, value);
    let bit = out.whole(BinOp::And, aligned, number(sign_bit(format)));
    out.whole(BinOp::Or, magnitude, bit)
}

fn align_sign(out: &mut Builder, format: Float, sign_format: Float, sign: Word) -> Word
    requires { Has out.old sign }
    ensures value {
        Gives out.old out.new result λ regs. Floats.aligned format sign_format (operand regs sign)
    }
    ensures exists { Makes out.old out.new result }
{
    match (format, sign_format) {
        (Float::F32, Float::F64) => out.whole(BinOp::Shr, sign, number(32)),
        (Float::F64, Float::F32) => out.whole(BinOp::Shl, sign, number(32)),
        _ => sign,
    }
}

fn magnitude(out: &mut Builder, format: Float, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        Gives out.old out.new result λ regs. Floats.magnitude format (operand regs value)
    }
    ensures exists { Makes out.old out.new result }
{
    out.whole(BinOp::And, value, number(sign_bit(format) - 1))
}

pub(crate) fn float_arithmetic(
    out: &mut Builder,
    op: FloatOp,
    f: Float,
    left: Word,
    right: Word,
) -> Word
    requires { Has out.old left × Has out.old right }
    ensures value {
        GivesIn out.old out.new result
          (λ world regs. Floats.is_clean f (operand regs left))
          λ world regs.
            Floats.arithmetic (floats_of world) f op (operand regs left) (operand regs right)
    }
    ensures exists { Makes out.old out.new result }
{
    let lhs = out.register(Class::Float, left);
    let rhs = out.register(Class::Float, right);
    let dst = out.next_register();
    word(out.define(
        Class::Float,
        Inst::FloatBin {
            op,
            f,
            dst,
            lhs,
            rhs,
        },
    ))
}

pub(crate) fn float_test(
    out: &mut Builder,
    cond: FloatCond,
    f: Float,
    left: Word,
    right: Word,
) -> Test
    requires { Has out.old left × Has out.old right }
    ensures value {
        Computes out.old out.new
          (λ _. true)
          λ regs. Mid.test regs result ≡ Floats.test f cond (operand regs left) (operand regs right)
    }
    ensures exists { MakesTest out.old out.new result }
{
    let lhs = out.register(Class::Float, left);
    let rhs = out.register(Class::Float, right);
    Test::Float { cond, f, lhs, rhs }
}

fn float_compare(out: &mut Builder, cond: FloatCond, format: Float, left: Word, right: Word) -> Word
    requires { Has out.old left × Has out.old right }
    ensures value {
        Gives out.old out.new result
          λ regs. bool_byte (Floats.test format cond (operand regs left) (operand regs right))
    }
    ensures exists { Makes out.old out.new result }
{
    let holds = float_test(out, cond, format, left, right);
    out.flag(holds)
}

/// Also takes the right one if the left is a NaN.
fn pick(out: &mut Builder, takes_right: Test, format: Float, left: Word, right: Word) -> Word
    requires { HasTest out.old takes_right × Has out.old left × Has out.old right }
    ensures value {
        Gives out.old out.new result λ regs.
          Floats.pick format (Mid.test regs takes_right) (operand regs left) (operand regs right)
    }
    ensures exists { Makes out.old out.new result }
{
    let picked = out.select(Class::Float, takes_right, right, left);
    unless_nan(out, format, left, picked, right)
}

fn unless_nan(out: &mut Builder, format: Float, tested: Word, usual: Word, on_nan: Word) -> Word
    requires { Has out.old tested × Has out.old usual × Has out.old on_nan }
    ensures value {
        Gives out.old out.new result λ regs.
          Floats.unless_nan format (operand regs tested) (operand regs usual) (operand regs on_nan)
    }
    ensures exists { Makes out.old out.new result }
{
    let is_number = float_test(out, FloatCond::Le, format, tested, tested);
    out.select(Class::Float, is_number, usual, on_nan)
}
