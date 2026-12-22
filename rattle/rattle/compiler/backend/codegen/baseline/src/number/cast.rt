// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Saturating casts, and casts of 128-bit integers. An integer comes and goes in `rdx:rax`.

ghost { from Rattle.assembler.specs.Labels use IsMade };
ghost { from Rattle.mir.specs.Meaning use format_of, operand_of };
ghost { from Rattle.x64_backend.specs.Emits use Adds, Agrees, EmitsUsing };
ghost { from Rattle.x64_backend.specs.Meaning use repr_from };
ghost { from Rattle.x64_refinement.specs.Internal.Codegen use is_scalar };
ghost { from Rattle.x64_refinement.specs.Internal.Frame use Plan, is_long };
ghost { use Rattle.x64_refinement.specs.Internal.Number.Cast as spec };
ghost { from RattleLemmas.Results use IfOk, OnOk };

use crate::codegen::Codegen;
use crate::frame::{Repr, Scalar};
use crate::long::Long;
use crate::long::values::{is_long, word_at};
use crate::number::float::patterns;
use crate::refusal::Refusal;
use assembler::Condition::*;
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Imm, Reg};
use assembler::{AluOp, BitsOp, Condition, Label, RelativeOp, ShiftOp};
use mir::{BinaryOp, Format, IntTy, Mode, Operand};

impl<'a> Codegen<'a> {
    pub fn long_cast(&mut self, operand: Operand, to: Repr) -> Result<(), Refusal>
        ensures {
            OnOk result (
              EmitsUsing self.old self.new
                (λ plan. spec.LongCast plan self.old.depth (operand_of operand) (repr_from to)))
        }
    {
        self.long_cast_from(self.operand_repr(operand)?, operand, to)?;
        Ok(())
    }

    fn long_cast_from(&mut self, from: Repr, operand: Operand, to: Repr) -> Result<(), Refusal>
        ensures {
            OnOk result (
              EmitsUsing self.old self.new (λ plan.
                spec.LongCastFrom plan self.old.depth
                  (repr_from from)
                  (operand_of operand)
                  (repr_from to)))
        }
    {
        match from {
            Repr::Scalar(Scalar::Float(format)) => {
                self.load_scalar(Rax, operand)?;
                self.float_to_long(format)?;
            }
            Repr::Scalar(Scalar::Bool | Scalar::Int(_))
            | Repr::Unit
            | Repr::Fixed(..)
            | Repr::Open(_) => cast_integer(self, operand, to)?,
        }
        Ok(())
    }

    pub fn expect_long(&self, repr: Repr) -> Result<(), Refusal>
        ensures {
            OnOk result
              ((plan : Plan) → Agrees plan self.now → is_long plan.shapes (repr_from repr) ≡ true)
        }
    {
        if !is_long(self, repr) {
            return Err(Refusal::IllTyped);
        }
        Ok(())
    }

    /// Scales the float down until it fits an `i64`, and shifts that back up.
    fn float_to_long(&mut self, format: Format) -> Result<(), Refusal>
        ensures {
            OnOk result (
              EmitsUsing self.old self.new
                (λ plan. spec.FloatToLong plan self.old.depth (format_of format)))
        }
    {
        let bits = patterns(format);

        self.emit(Mov(Rcx, Reg(Rax)));
        self.mask(AluOp::And, Rcx, bits.infinity);
        self.emit(ShiftImm(ShiftOp::Shr, Rcx, bits.fraction_bits));
        self.excess(bits.bias + 62);

        self.scale(AluOp::Sub, format);
        self.float_to_int(format, IntTy::I64);
        self.sign_of(Rdx, Rax, true);
        self.long_shift(BinaryOp::Shl(Mode::Strict), Long { signed: true })?;
        Ok(())
    }

    /// Shifts the integer down until it fits an `i64`, and scales the float back up. A lost bit sets
    /// the lowest one, so that it rounds the same way.
    fn long_to_float(&mut self, long: Long, format: Format) -> Result<(), Refusal>
        ensures {
            OnOk result (
              EmitsUsing self.old self.new
                (λ plan. spec.LongToFloat plan self.old.depth long.signed (format_of format)))
        }
    {
        let number = self.widen(long.signed)?;

        self.count_zeros(BitsOp::Tzcnt, Rax, Rdx);
        self.emit(Mov(R9, Reg(Rax)));

        self.load_pair(number);
        self.sign_of(Rcx, Rdx, long.signed);
        self.emit(Alu(AluOp::Xor, Rax, Reg(Rcx)));
        self.emit(Alu(AluOp::Xor, Rdx, Reg(Rcx)));
        self.count_zeros(BitsOp::Lzcnt, Rdx, Rax);
        self.emit(Mov(Rcx, Imm(128)));
        self.emit(Alu(AluOp::Sub, Rcx, Reg(Rax)));
        self.excess(63);
        self.emit(Mov(R8, Reg(Rcx)));

        self.load_pair(number);
        self.long_shift(BinaryOp::Shr(Mode::Strict), long)?;
        self.emit(Mov(Rcx, Imm(0)));
        self.emit(Alu(AluOp::Cmp, R9, Reg(R8)));
        self.emit(Set(Below, Rcx));
        self.emit(Alu(AluOp::Or, Rax, Reg(Rcx)));

        self.int_to_float(IntTy::I64, format);
        self.emit(Mov(Rcx, Reg(R8)));
        self.scale(AluOp::Add, format);
        Ok(())
    }

    /// Takes a number from `rcx`, stopping at zero.
    fn excess(&mut self, over: u32)
        requires { over ≤ 0xFFFF }
        ensures { Adds self.old self.new (spec.Excess over) }
    {
        self.emit(Mov(Rdx, Imm(0)));
        self.emit(Alu(AluOp::Sub, Rcx, Imm(over as i32)));
        self.emit(Cmov(Below, Rcx, Rdx));
    }

    /// Changes the exponent of the float in `rax` by `rcx`.
    fn scale(&mut self, op: AluOp, format: Format)
        ensures { Adds self.old self.new (spec.Scale op (format_of format)) }
    {
        self.emit(Mov(Rdx, Reg(Rcx)));
        self.emit(ShiftImm(ShiftOp::Shl, Rdx, patterns(format).fraction_bits));
        self.emit(Alu(op, Rax, Reg(Rdx)));
    }

    pub fn saturating_cast(&mut self, operand: Operand, to: Repr) -> Result<(), Refusal>
        ensures {
            OnOk result (
              EmitsUsing self.old self.new (λ plan.
                spec.SaturatingCast plan self.old.depth (operand_of operand) (repr_from to)))
        }
    {
        self.saturating_cast_from(self.operand_repr(operand)?, operand, to)?;
        Ok(())
    }

    fn saturating_cast_from(
        &mut self,
        from: Repr,
        operand: Operand,
        to: Repr,
    ) -> Result<(), Refusal>
        ensures {
            OnOk result (
              EmitsUsing self.old self.new (λ plan.
                spec.SaturatingCastFrom plan self.old.depth
                  (repr_from from)
                  (operand_of operand)
                  (repr_from to)))
        }
    {
        match from {
            Repr::Scalar(Scalar::Float(format)) => saturate_float(self, format, operand, to)?,
            Repr::Scalar(Scalar::Bool | Scalar::Int(_))
            | Repr::Unit
            | Repr::Fixed(..)
            | Repr::Open(_) => saturate_integer(self, operand, to)?,
        }
        Ok(())
    }

    fn saturate_pair(&mut self, signed: bool, to: Repr) -> Result<(), Refusal>
        ensures {
            OnOk result (
              EmitsUsing self.old self.new
                (λ plan. spec.SaturatePair plan self.old.depth signed (repr_from to)))
        }
    {
        match self.as_long(to) {
            Some(long) => {
                let exact = self.widen(signed)?;
                self.narrow_long(exact, Mode::Saturating, long, signed);
            }
            None => self.narrow(Mode::Saturating, to.expect_scalar()?, signed),
        }
        Ok(())
    }

    /// An integer type's width, and whether it is signed.
    fn range_of(&self, to: Repr) -> Result<(u32, bool), Refusal>
        ensures bounds { IfOk result λ it. 8 ≤ it.0 × it.0 ≤ 128 }
        ensures range {
            IfOk result λ it. (plan : Plan)
              → Agrees plan self.now
              → (it.0 ≡ spec.width_of plan (repr_from to))
                × (it.1 ≡ spec.sign_of plan (repr_from to))
                × (is_long plan.shapes (repr_from to) || is_scalar (repr_from to) ≡ true)
        }
    {
        match self.as_long(to) {
            Some(long) => Ok((128, long.signed)),
            None => {
                let scalar = to.expect_scalar()?;
                Ok((scalar.bits() as u32, scalar.is_signed()))
            }
        }
    }

    fn convert_in_range(&mut self, format: Format, to: Repr) -> Result<(), Refusal>
        ensures {
            OnOk result (
              EmitsUsing self.old self.new
                (λ plan. spec.ConvertInRange plan self.old.depth (format_of format) (repr_from to)))
        }
    {
        match to {
            Repr::Scalar(scalar) => self.convert(Scalar::Float(format), scalar),
            _ => self.float_to_long(format)?,
        }
        Ok(())
    }

    /// Jumps with this number, if the float in `rsi` compares so with a bound.
    fn give_if(
        &mut self,
        format: Format,
        condition: Condition,
        bound: u64,
        number: u128,
        done: Label,
    )
        requires { IsMade self.old.asm done }
        ensures {
            Adds self.old self.new (spec.GiveIf (format_of format) condition bound number done)
        }
    {
        self.load_word(Rax, word_at(number, 0));
        self.load_word(Rdx, word_at(number, 8));
        self.load_word(Rcx, bound);
        self.compare_floats(format, Rsi, Rcx);
        self.asm.jump(RelativeOp::JumpIf(condition), done);
    }
}

fn saturate_integer(pass: &mut Codegen<'_>, operand: Operand, to: Repr) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new
            (λ plan. spec.SaturateInteger plan pass.old.depth (operand_of operand) (repr_from to)))
    }
{
    let signed = pass.load_long(Rax, Rdx, operand)?;
    pass.saturate_pair(signed, to)?;
    Ok(())
}

fn saturate_float(
    pass: &mut Codegen<'_>,
    format: Format,
    operand: Operand,
    to: Repr,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new (λ plan.
            spec.SaturateFloat plan pass.old.depth
              (format_of format)
              (operand_of operand)
              (repr_from to)))
    }
{
    let (width, signed) = pass.range_of(to)?;
    let done = pass.fresh_label();
    let to_done = done.label();

    pass.load_scalar(Rsi, operand)?;
    pass.give_if(format, Parity, 0, 0, to_done);
    pass.give_if(
        format,
        AboveOrEqual,
        upper_bound(width, signed, format),
        largest(width, signed),
        to_done,
    );
    pass.give_if(
        format,
        BelowOrEqual,
        lower_bound(width, signed, format),
        smallest(width, signed),
        to_done,
    );

    pass.emit(Mov(Rax, Reg(Rsi)));
    pass.convert_in_range(format, to)?;
    pass.bind_label(done);
    Ok(())
}

fn cast_integer(pass: &mut Codegen<'_>, operand: Operand, to: Repr) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new
            (λ plan. spec.CastInteger plan pass.old.depth (operand_of operand) (repr_from to)))
    }
{
    match to {
        Repr::Scalar(Scalar::Float(format)) => {
            let signed = pass.load_long(Rax, Rdx, operand)?;
            pass.long_to_float(Long { signed }, format)?;
        }
        Repr::Scalar(scalar @ (Scalar::Bool | Scalar::Int(_))) => {
            pass.word_of(Rax, operand, 0)?;
            pass.extend(scalar);
        }
        Repr::Unit | Repr::Fixed(..) | Repr::Open(_) => {
            pass.expect_long(to)?;
            pass.load_long(Rax, Rdx, operand)?;
        }
    }
    Ok(())
}

fn largest(width: u32, signed: bool) -> u128
    requires { 8 ≤ width × width ≤ 128 }
    ensures { result ≡ spec.largest_long width signed }
{
    u128::MAX >> (128 - (width - signed as u32))
}

fn smallest(width: u32, signed: bool) -> u128
    requires { 8 ≤ width × width ≤ 128 }
    ensures { result ≡ spec.smallest_long width signed }
{
    if signed {
        u128::MAX - largest(width, signed)
    } else {
        0
    }
}

/// The least float that is too large.
fn upper_bound(width: u32, signed: bool, format: Format) -> u64
    requires { 8 ≤ width × width ≤ 128 }
    ensures { result ≡ spec.upper_bound width signed (format_of format) }
{
    let magnitude = (width - signed as u32) as u64;

    match format {
        Format::Binary32 => (127 + magnitude) * (1 << 23),
        Format::Binary64 => (1023 + magnitude) * (1 << 52),
    }
}

fn lower_bound(width: u32, signed: bool, format: Format) -> u64
    requires { 8 ≤ width × width ≤ 128 }
    ensures { result ≡ spec.lower_bound width signed (format_of format) }
{
    if signed {
        patterns(format).sign | upper_bound(width, signed, format)
    } else {
        0
    }
}
