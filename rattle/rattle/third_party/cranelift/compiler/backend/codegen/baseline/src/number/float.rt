//===-- X86ISelLowering.cpp - X86 DAG Lowering Implementation -------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// Copyright 2012 the V8 project authors. All rights reserved.
// Use of this source code is governed by a BSD-style license that can be
// found in the LICENSE file.
// Modified by Anthropic, 2026-12-14

//! Operators and casts on floats. As with an integer, the bits come and go in `rax`.

ghost {
  from Rattle.mir.specs.Meaning use
    binary_op_of, format_of, int_ty_of, operand_of, rounding_of, unary_op_of
};
ghost { from Rattle.mir.types use ty-IntTy as IntTy };
ghost { from Rattle.x64_backend.specs.Emits use Adds, Emits };
ghost { from Rattle.x64_backend.specs.Meaning use scalar_from };
ghost { use Rattle.x64_refinement.specs.Internal.Number.Float as spec };
ghost { from RattleLanguage.Value use eqb_Format };
ghost { from RattleLemmas.Results use OnOk };

use crate::codegen::Codegen;
use crate::frame::Scalar;
use crate::number::remainder::float_remainder;
use crate::refusal::Refusal;
use assembler::Condition::*;
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Imm, Reg};
use assembler::Xmm::{Xmm0, Xmm1};
use assembler::{AluOp, Condition, FloatOp, Precision, Register, RelativeOp, ShiftOp, Width};
use mir::{BinaryOp, Format, IntTy, Operand, Rounding, UnaryOp};

/// Bit patterns of one format.
#[derive(Clone, Copy)]
pub struct Patterns {
    pub sign: u64,
    pub canonical_nan: u64,
    pub infinity: u64,
    pub half: u64,
    pub fraction_bits: u8,
    pub bias: u32,
    /// The largest number below one half.
    almost_half: u64,
    two_to_the_63: u64,
}

pub fn patterns(format: Format) -> Patterns
    ensures sign { result.sign ≡ spec.sign_pattern (format_of format) }
    ensures canonical_nan { result.canonical_nan ≡ spec.nan_pattern (format_of format) }
    ensures infinity { result.infinity ≡ spec.infinity_pattern (format_of format) }
    ensures half { result.half ≡ spec.half_pattern (format_of format) }
    ensures almost_half { result.almost_half ≡ spec.almost_half (format_of format) }
    ensures two_to_the_63 { result.two_to_the_63 ≡ spec.two_to_the_63 (format_of format) }
    ensures fraction_bits { result.fraction_bits ≡ spec.fraction_bits (format_of format) }
    ensures bias { result.bias ≡ spec.exponent_bias (format_of format) }
    ensures bounds { 1 ≤ result.sign × result.fraction_bits ≤ 52 × result.bias ≤ 1023 }
{
    match format {
        Format::Binary32 => Patterns {
            sign: 1 << 31,
            canonical_nan: 0x7FC0_0000,
            infinity: 0x7F80_0000,
            half: 0x3F00_0000,
            fraction_bits: 23,
            bias: 127,
            almost_half: 0x3EFF_FFFF,
            two_to_the_63: 0x5F00_0000,
        },
        Format::Binary64 => Patterns {
            sign: 1 << 63,
            canonical_nan: 0x7FF8_0000_0000_0000,
            infinity: 0x7FF0_0000_0000_0000,
            half: 0x3FE0_0000_0000_0000,
            fraction_bits: 52,
            bias: 1023,
            almost_half: 0x3FDF_FFFF_FFFF_FFFF,
            two_to_the_63: 0x43E0_0000_0000_0000,
        },
    }
}

pub fn precision(format: Format) -> Precision
    ensures { result ≡ spec.precision_of (format_of format) }
{
    match format {
        Format::Binary32 => Precision::Single,
        Format::Binary64 => Precision::Double,
    }
}

fn is_same_format(left: Format, right: Format) -> bool
    ensures { result ≡ eqb_Format (format_of left) (format_of right) }
{
    match (left, right) {
        (Format::Binary32, Format::Binary32) | (Format::Binary64, Format::Binary64) => true,
        (Format::Binary32, Format::Binary64) | (Format::Binary64, Format::Binary32) => false,
    }
}

impl<'a> Codegen<'a> {
    pub fn float_unary(&mut self, op: UnaryOp, format: Format) -> Result<(), Refusal>
        ensures {
            OnOk result
              (Adds self.old self.new (spec.FloatUnary (format_of format) (unary_op_of op)))
        }
    {
        match op {
            UnaryOp::Neg => self.mask(AluOp::Xor, Rax, patterns(format).sign),
            UnaryOp::Abs(_) => self.mask(AluOp::And, Rax, patterns(format).sign - 1),

            UnaryOp::IsNan => {
                self.test_for_nan(format);
                self.set(Parity);
            }
            UnaryOp::Canonical => {
                self.load_word(Rcx, patterns(format).canonical_nan);
                self.test_for_nan(format);
                self.emit(Cmov(Parity, Rax, Rcx));
            }

            UnaryOp::Sqrt(_) => self.arithmetic(FloatOp::Sqrt, format, Rax),
            UnaryOp::ToWhole(_, rounding) => self.round(rounding, format),
            _ => return Err(Refusal::IllTyped),
        }
        Ok(())
    }

    pub fn float_binary(
        &mut self,
        op: BinaryOp,
        format: Format,
        right: Operand,
    ) -> Result<(), Refusal>
        ensures {
            OnOk result (
              Emits self.old self.new (λ plan.
                spec.FloatBinary plan (binary_op_of op) (format_of format) (operand_of right)))
        }
    {
        self.load_scalar(Rcx, right)?;
        self.float_operator(op, format, self.operand_repr(right)?.expect_scalar()?)?;
        Ok(())
    }

    fn float_operator(&mut self, op: BinaryOp, format: Format, right: Scalar) -> Result<(), Refusal>
        ensures {
            OnOk result (
              Emits self.old self.new (λ plan.
                spec.FloatOperator (format_of format) (scalar_from right) (binary_op_of op)))
        }
    {
        match op {
            BinaryOp::Add(_) => self.arithmetic(FloatOp::Add, format, Rcx),
            BinaryOp::Sub(_) => self.arithmetic(FloatOp::Sub, format, Rcx),
            BinaryOp::Mul(_) => self.arithmetic(FloatOp::Mul, format, Rcx),
            BinaryOp::Div(_) => self.arithmetic(FloatOp::Div, format, Rcx),
            BinaryOp::Rem(_) => float_remainder(self, format),
            BinaryOp::Min(_) => self.take_right_if(format, Rax, Rcx),
            BinaryOp::Max(_) => self.take_right_if(format, Rcx, Rax),
            BinaryOp::Minimum(_) => self.by_order(format, Rax, Rcx),
            BinaryOp::Maximum(_) => self.by_order(format, Rcx, Rax),
            BinaryOp::CopySign => self.copy_sign(format, right),

            // A NaN sets the flags for equal and below too, so only `Above` needs no second test.
            BinaryOp::Eq => self.test_twice(format, Equal, AluOp::And, NoParity),
            BinaryOp::Ne => self.test_twice(format, NotEqual, AluOp::Or, Parity),
            BinaryOp::Lt => self.test(format, Rcx, Above, Rax),
            BinaryOp::Le => self.test(format, Rcx, AboveOrEqual, Rax),
            BinaryOp::Gt => self.test(format, Rax, Above, Rcx),
            BinaryOp::Ge => self.test(format, Rax, AboveOrEqual, Rcx),
            _ => return Err(Refusal::IllTyped),
        }
        Ok(())
    }

    fn arithmetic(&mut self, op: FloatOp, format: Format, right: Register)
        ensures { Adds self.old self.new (spec.FloatArithmetic (format_of format) op right) }
    {
        self.emit(ToXmm(Xmm0, Rax));
        self.emit(ToXmm(Xmm1, right));
        self.emit(Float(op, precision(format), Xmm0, Xmm1));
        self.emit(FromXmm(precision(format), Rax, Xmm0));
    }

    pub fn mask(&mut self, op: AluOp, register: Register, bits: u64)
        ensures { Adds self.old self.new (spec.Mask op register bits) }
    {
        let bits = self.word(bits, Rdx);
        self.emit(Alu(op, register, bits));
    }

    pub fn compare_floats(&mut self, format: Format, left: Register, right: Register)
        ensures { Adds self.old self.new (spec.CompareFloats (format_of format) left right) }
    {
        self.emit(ToXmm(Xmm0, left));
        self.emit(ToXmm(Xmm1, right));
        self.emit(Ucomis(precision(format), Xmm0, Xmm1));
    }

    /// Replaces `rax` by `rcx` if they are in this order, or if `rax` is a NaN.
    fn take_right_if(&mut self, format: Format, greater: Register, less: Register)
        ensures { Adds self.old self.new (spec.TakeRightIf (format_of format) greater less) }
    {
        self.compare_floats(format, greater, less);
        self.emit(Cmov(Above, Rax, Rcx));
        self.test_for_nan(format);
        self.emit(Cmov(Parity, Rax, Rcx));
    }

    /// Chooses by whether `rax` is less than `rcx`, where -0 is less than 0. A NaN gives a NaN.
    fn by_order(&mut self, format: Format, if_less: Register, otherwise: Register)
        ensures { Adds self.old self.new (spec.ByOrder (format_of format) if_less otherwise) }
    {
        // The choice if they are equal.
        self.emit(Mov(Rsi, Reg(otherwise)));
        self.mask(AluOp::Cmp, Rax, patterns(format).sign);
        self.emit(Cmov(AboveOrEqual, Rsi, if_less));

        self.compare_floats(format, Rcx, Rax);
        self.emit(Cmov(NotEqual, Rsi, otherwise));
        self.emit(Cmov(Above, Rsi, if_less));

        self.load_word(Rax, patterns(format).canonical_nan);
        self.emit(Cmov(NoParity, Rax, Rsi));
    }

    fn test_for_nan(&mut self, format: Format)
        ensures { Adds self.old self.new (spec.TestForNan (format_of format)) }
    {
        self.compare_floats(format, Rax, Rax);
    }

    fn test(&mut self, format: Format, left: Register, condition: Condition, right: Register)
        ensures { Adds self.old self.new (spec.TestFloats (format_of format) left condition right) }
    {
        self.compare_floats(format, left, right);
        self.set(condition);
    }

    fn test_twice(&mut self, format: Format, first: Condition, op: AluOp, second: Condition)
        ensures { Adds self.old self.new (spec.TestTwice (format_of format) first op second) }
    {
        self.compare_floats(format, Rax, Rcx);
        self.emit(Set(first, Rax));
        self.emit(Set(second, Rcx));
        self.emit(Alu(op, Rax, Reg(Rcx)));
        self.emit(ZeroExtend(Rax, Width::Bits8));
    }

    /// Moves the sign of `rcx` to where this format has it.
    fn align_sign(&mut self, format: Format, right: Scalar)
        ensures { Adds self.old self.new (spec.AlignSign (format_of format) (scalar_from right)) }
    {
        match (format, right) {
            (Format::Binary32, Scalar::Float(Format::Binary64)) => {
                self.emit(ShiftImm(ShiftOp::Shr, Rcx, 32))
            }
            (Format::Binary64, Scalar::Float(Format::Binary32)) => {
                self.emit(ShiftImm(ShiftOp::Shl, Rcx, 32))
            }
            _ => {}
        }
    }

    fn copy_sign(&mut self, format: Format, right: Scalar)
        ensures { Adds self.old self.new (spec.CopySign (format_of format) (scalar_from right)) }
    {
        self.align_sign(format, right);
        self.mask(AluOp::And, Rcx, patterns(format).sign);
        self.mask(AluOp::And, Rax, patterns(format).sign - 1);
        self.emit(Alu(AluOp::Or, Rax, Reg(Rcx)));
    }

    fn round(&mut self, rounding: Rounding, format: Format)
        ensures {
            Adds self.old self.new (spec.RoundFloat (format_of format) (rounding_of rounding))
        }
    {
        match rounding {
            Rounding::TowardZero => self.round_with(assembler::Rounding::TowardZero, format),
            Rounding::TowardNegative => {
                self.round_with(assembler::Rounding::TowardNegative, format)
            }
            Rounding::TowardPositive => {
                self.round_with(assembler::Rounding::TowardPositive, format)
            }
            Rounding::TiesEven => self.round_with(assembler::Rounding::TiesEven, format),

            // x86 lacks this one, so move almost a half away from zero and then truncate.
            Rounding::TiesAway => {
                self.emit(Mov(Rcx, Reg(Rax)));
                self.mask(AluOp::And, Rcx, patterns(format).sign);
                self.mask(AluOp::Or, Rcx, patterns(format).almost_half);
                self.arithmetic(FloatOp::Add, format, Rcx);
                self.round_with(assembler::Rounding::TowardZero, format);
            }
        }
    }

    fn round_with(&mut self, direction: assembler::Rounding, format: Format)
        ensures { Adds self.old self.new (spec.RoundWith (format_of format) direction) }
    {
        self.arithmetic(FloatOp::Round(direction), format, Rax);
    }

    pub fn float_to_float(&mut self, from: Format, to: Format)
        ensures { Adds self.old self.new (spec.ChangeFormat (format_of from) (format_of to)) }
    {
        if is_same_format(from, to) {
            return;
        }

        self.emit(ToXmm(Xmm0, Rax));
        self.emit(FloatToFloat(precision(to), Xmm0, Xmm0));
        self.emit(FromXmm(precision(to), Rax, Xmm0));
    }

    pub fn int_to_float(&mut self, from: IntTy, to: Format)
        ensures { Adds self.old self.new (spec.ConvertToFloat (int_ty_of from) (format_of to)) }
    {
        match from {
            IntTy::U64 => u64_to_float(self, to),
            _ => self.signed_to_float(to),
        }
    }

    fn signed_to_float(&mut self, to: Format)
        ensures { Adds self.old self.new (spec.SignedToFloat (format_of to)) }
    {
        self.emit(IntToFloat(precision(to), Xmm0, Rax));
        self.emit(FromXmm(precision(to), Rax, Xmm0));
    }

    pub fn float_to_int(&mut self, from: Format, to: IntTy)
        ensures { Adds self.old self.new (spec.ConvertToInt (format_of from) (int_ty_of to)) }
    {
        match to {
            IntTy::U64 => float_to_u64(self, from),
            _ => self.float_to_signed(from),
        }
    }

    fn float_to_signed(&mut self, from: Format)
        ensures { Adds self.old self.new (spec.FloatToSigned (format_of from)) }
    {
        self.emit(ToXmm(Xmm0, Rax));
        self.emit(FloatToInt(precision(from), Rax, Xmm0));
    }
}

fn u64_to_float(pass: &mut Codegen<'_>, to: Format)
    ensures { Adds pass.old pass.new (spec.ConvertToFloat (int_ty_of IntTy.U64) (format_of to)) }
{
    let large = pass.asm.new_label();
    let to_large = large.label();
    let done = pass.asm.new_label();
    let to_done = done.label();

    pass.jump_if(Rax, Less, Imm(0), to_large);
    pass.signed_to_float(to);
    pass.asm.jump(RelativeOp::Jump, to_done);

    // Convert half of it, keeping the lowest bit so that it rounds the same way, and double that.
    pass.asm.bind(large);
    pass.emit(Mov(Rcx, Reg(Rax)));
    pass.emit(Alu(AluOp::And, Rcx, Imm(1)));
    pass.emit(ShiftImm(ShiftOp::Shr, Rax, 1));
    pass.emit(Alu(AluOp::Or, Rax, Reg(Rcx)));
    pass.signed_to_float(to);
    pass.arithmetic(FloatOp::Add, to, Rax);
    pass.asm.bind(done);
}

fn float_to_u64(pass: &mut Codegen<'_>, from: Format)
    ensures { Adds pass.old pass.new (spec.ConvertToInt (format_of from) (int_ty_of IntTy.U64)) }
{
    let done = pass.asm.new_label();
    let to_done = done.label();

    pass.emit(Mov(Rsi, Reg(Rax)));
    pass.float_to_signed(from);
    pass.jump_if(Rax, GreaterOrEqual, Imm(0), to_done);

    // It doesn't fit an `i64`, so take 2^63 off first and put it back after.
    pass.emit(Mov(Rax, Reg(Rsi)));
    pass.load_word(Rcx, patterns(from).two_to_the_63);
    pass.arithmetic(FloatOp::Sub, from, Rcx);
    pass.float_to_signed(from);
    pass.mask(AluOp::Add, Rax, 1 << 63);
    pass.asm.bind(done);
}
