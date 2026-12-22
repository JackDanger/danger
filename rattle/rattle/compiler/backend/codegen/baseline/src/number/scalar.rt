// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operators and casts on integers and Booleans. The left operand and the result are in `rax`.

ghost { from Rattle.mir.specs.Meaning use binary_op_of, operand_of, unary_op_of };
ghost { from Rattle.x64_backend.specs.Emits use Adds, Agrees, Emits };
ghost { from Rattle.x64_backend.specs.Meaning use repr_from, scalar_from };
ghost { use Rattle.x64_refinement.specs.Internal.Codegen as shared };
ghost { use Rattle.x64_refinement.specs.Internal.Frame };
ghost { from Rattle.x64_refinement.specs.Internal.Frame use Plan };
ghost { from Rattle.x64_refinement.specs.Internal.Number.Float use SetBit };
ghost { use Rattle.x64_refinement.specs.Internal.Number.Scalar as spec };
ghost { from RattleLemmas.Results use OnOk };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::codegen::Codegen;
use crate::frame::{Repr, Scalar};
use crate::long::values::is_long;
use crate::refusal::Refusal;
use assembler::Condition::*;
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Imm, Reg};
use assembler::{AluOp, Condition, ShiftOp, Source, Width};
use mir::{BinaryOp, Format, IntTy, Mode, Operand, UnaryOp};

impl Scalar {
    pub fn width(self) -> Width
        ensures { result ≡ shared.scalar_width (scalar_from self) }
    {
        match self {
            Scalar::Bool | Scalar::Int(IntTy::U8 | IntTy::I8) => Width::Bits8,
            Scalar::Int(IntTy::U16 | IntTy::I16) => Width::Bits16,
            Scalar::Int(IntTy::U32 | IntTy::I32) | Scalar::Float(Format::Binary32) => Width::Bits32,
            Scalar::Int(_) | Scalar::Float(Format::Binary64) => Width::Bits64,
        }
    }

    pub fn is_signed(self) -> bool
        ensures { result ≡ shared.has_sign (scalar_from self) }
    {
        matches!(
            self,
            Scalar::Int(IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::I128)
        )
    }

    /// A constant's bits, extended to 64.
    pub fn extended(self, bits: u64) -> u64
        ensures { result ≡ shared.extended (scalar_from self) bits }
    {
        let sign_bit: u64 = match self {
            Scalar::Int(IntTy::I8) => 0x80,
            Scalar::Int(IntTy::I16) => 0x8000,
            Scalar::Int(IntTy::I32) => 0x8000_0000,
            _ => return bits,
        };

        if bits < sign_bit {
            bits
        } else {
            bits.wrapping_sub(2 * sign_bit)
        }
    }
}

impl<'a> Codegen<'a> {
    /// Extends the low bits of `rax` to all 64.
    pub fn extend(&mut self, scalar: Scalar)
        ensures { Adds self.old self.new (shared.Extend (scalar_from scalar)) }
    {
        if scalar.is_signed() {
            self.extend_if_signed(scalar);
        } else {
            self.zero_extend(scalar.width());
        }
    }

    /// The same, when the high bits are already zero.
    pub fn extend_if_signed(&mut self, scalar: Scalar)
        ensures { Adds self.old self.new (shared.ExtendIfSigned (scalar_from scalar)) }
    {
        if let Scalar::Int(IntTy::I8 | IntTy::I16 | IntTy::I32) = scalar {
            self.emit(SignExtend(Rax, scalar.width()));
        }
    }

    pub fn zero_extend(&mut self, width: Width)
        ensures { Adds self.old self.new (shared.ZeroExtendTo width) }
    {
        if !matches!(width, Width::Bits64) {
            self.emit(ZeroExtend(Rax, width));
        }
    }

    pub fn unary(&mut self, op: UnaryOp, scalar: Scalar) -> Result<(), Refusal>
        ensures {
            OnOk result
              (Emits self.old self.new (λ plan. spec.Unary (unary_op_of op) (scalar_from scalar)))
        }
    {
        match (op, scalar) {
            (_, Scalar::Float(format)) => self.float_unary(op, format)?,
            (UnaryOp::Neg, Scalar::Int(_)) => self.emit(Imul(Rax, Imm(-1))),
            (UnaryOp::Not, Scalar::Bool) => self.emit(Alu(AluOp::Xor, Rax, Imm(1))),
            (UnaryOp::Not, Scalar::Int(_)) => {
                self.emit(Alu(AluOp::Xor, Rax, Imm(-1)));
                self.extend(scalar);
            }
            _ => self.integer_unary(op, scalar)?,
        }
        Ok(())
    }

    pub fn binary(&mut self, op: BinaryOp, scalar: Scalar, right: Operand) -> Result<(), Refusal>
        ensures {
            OnOk result (
              Emits self.old self.new (λ plan.
                spec.Binary plan (binary_op_of op) (scalar_from scalar) (operand_of right)))
        }
    {
        match scalar {
            Scalar::Float(format) => self.float_binary(op, format, right)?,
            Scalar::Bool | Scalar::Int(_) => self.any_word_binary(op, scalar, right)?,
        }
        Ok(())
    }

    fn any_word_binary(
        &mut self,
        op: BinaryOp,
        scalar: Scalar,
        right: Operand,
    ) -> Result<(), Refusal>
        ensures {
            OnOk result (
              Emits self.old self.new (λ plan.
                spec.AnyWordBinary plan (binary_op_of op) (scalar_from scalar) (operand_of right)))
        }
    {
        let repr = self.operand_repr(right)?;
        if is_common(op) & is_scalar(repr) {
            self.word_binary(op, scalar, right)?;
            return Ok(());
        }

        self.expect_number(repr)?;
        self.integer_binary(op, scalar, right)?;
        Ok(())
    }

    pub fn expect_number(&self, repr: Repr) -> Result<(), Refusal>
        ensures {
            OnOk result (
              (plan : Plan)
              → Agrees plan self.now
              → shared.is_scalar (repr_from repr) || Frame.is_long plan.shapes (repr_from repr)
                ≡ true)
        }
    {
        if !is_scalar(repr) && !is_long(self, repr) {
            return Err(Refusal::IllTyped);
        }
        Ok(())
    }

    pub fn word_binary(
        &mut self,
        op: BinaryOp,
        scalar: Scalar,
        right: Operand,
    ) -> Result<(), Refusal>
        requires common { spec.is_common (binary_op_of op) ≡ true }
        requires compiled { spec.IsCompiled (binary_op_of op) }
        ensures {
            OnOk result (
              Emits self.old self.new (λ plan.
                spec.WordBinary plan (binary_op_of op) (scalar_from scalar) (operand_of right)))
        }
    {
        let right = self.source(right, Rcx)?;
        self.word_operator(op, scalar.is_signed(), right);

        if may_wrap(op) {
            self.extend(scalar);
        }
        Ok(())
    }

    fn word_operator(&mut self, op: BinaryOp, signed: bool, right: Source)
        requires { spec.is_common (binary_op_of op) ≡ true }
        ensures { Adds self.old self.new (spec.WordOperator signed right (binary_op_of op)) }
    {
        match op {
            BinaryOp::Add(_) => self.emit(Alu(AluOp::Add, Rax, right)),
            BinaryOp::Sub(_) => self.emit(Alu(AluOp::Sub, Rax, right)),
            BinaryOp::Mul(_) => self.emit(Imul(Rax, right)),
            BinaryOp::Div(_) => self.divide(signed, right),
            BinaryOp::Rem(_) => {
                self.divide(signed, right);
                self.emit(Mov(Rax, Reg(Rdx)));
            }

            BinaryOp::BitAnd => self.emit(Alu(AluOp::And, Rax, right)),
            BinaryOp::BitOr => self.emit(Alu(AluOp::Or, Rax, right)),
            BinaryOp::BitXor => self.emit(Alu(AluOp::Xor, Rax, right)),
            BinaryOp::Shl(_) => self.shift(ShiftOp::Shl, right),
            BinaryOp::Shr(_) => self.shift(if signed { ShiftOp::Sar } else { ShiftOp::Shr }, right),

            BinaryOp::Eq => self.compare(Equal, right),
            BinaryOp::Ne => self.compare(NotEqual, right),
            BinaryOp::Lt => self.compare(if signed { Less } else { Below }, right),
            BinaryOp::Le => self.compare(if signed { LessOrEqual } else { BelowOrEqual }, right),
            BinaryOp::Gt => self.compare(if signed { Greater } else { Above }, right),
            BinaryOp::Ge => self.compare(if signed { GreaterOrEqual } else { AboveOrEqual }, right),

            _ => unreachable!(),
        }
    }

    /// Leaves the quotient in `rax` and the remainder in `rdx`.
    pub fn divide(&mut self, signed: bool, right: Source)
        ensures { Adds self.old self.new (spec.Divide signed right) }
    {
        self.emit(Mov(Rcx, right));

        if signed {
            self.emit(Cqo);
            self.emit(Idiv(Rcx));
        } else {
            self.emit(Mov(Rdx, Imm(0)));
            self.emit(Div(Rcx));
        }
    }

    fn shift(&mut self, op: ShiftOp, right: Source)
        ensures { Adds self.old self.new (spec.ShiftBy op right) }
    {
        self.emit(Mov(Rcx, right));
        self.emit(Shift(op, Rax));
    }

    pub fn compare(&mut self, condition: Condition, right: Source)
        ensures { Adds self.old self.new (spec.CompareWith condition right) }
    {
        self.emit(Alu(AluOp::Cmp, Rax, right));
        self.set(condition);
    }

    pub fn set(&mut self, condition: Condition)
        ensures { Adds self.old self.new (SetBit condition) }
    {
        self.emit(Set(condition, Rax));
        self.emit(ZeroExtend(Rax, Width::Bits8));
    }

    /// Gives the same number, or as near as the type has. An integer that doesn't fit is left as it is.
    pub fn convert(&mut self, from: Scalar, to: Scalar)
        ensures { Adds self.old self.new (spec.ConvertScalar (scalar_from from) (scalar_from to)) }
    {
        match (from, to) {
            (Scalar::Float(from), Scalar::Float(to)) => self.float_to_float(from, to),
            (Scalar::Float(from), Scalar::Int(to)) => self.float_to_int(from, to),
            (Scalar::Int(from), Scalar::Float(to)) => self.int_to_float(from, to),
            _ => {}
        }
    }
}

fn is_scalar(repr: Repr) -> bool
    ensures { result ≡ shared.is_scalar (repr_from repr) }
{
    matches!(repr, Repr::Scalar(_))
}

/// Any other operator's result is already in range, or is undefined.
fn may_wrap(op: BinaryOp) -> bool
    ensures { result ≡ spec.may_wrap (binary_op_of op) }
{
    match op {
        BinaryOp::Add(mode) | BinaryOp::Sub(mode) | BinaryOp::Mul(mode) =>
            matches!(mode, Mode::Wrapping),
        BinaryOp::Shl(_) => true,
        _ => false,
    }
}

/// The other operators are in `integer.rt`.
fn is_common(op: BinaryOp) -> bool
    ensures compiled { IsTrue result → spec.IsCompiled (binary_op_of op) }
    ensures is { result ≡ spec.is_common (binary_op_of op) }
{
    match op {
        BinaryOp::Add(mode) | BinaryOp::Sub(mode) | BinaryOp::Mul(mode) =>
            !matches!(mode, Mode::Saturating),
        BinaryOp::Div(mode) | BinaryOp::Rem(mode) | BinaryOp::Shl(mode) | BinaryOp::Shr(mode) =>
            matches!(mode, Mode::Strict),
        _ => matches!(
            op,
            BinaryOp::BitAnd
                | BinaryOp::BitOr
                | BinaryOp::BitXor
                | BinaryOp::Eq
                | BinaryOp::Ne
                | BinaryOp::Lt
                | BinaryOp::Le
                | BinaryOp::Gt
                | BinaryOp::Ge
        ),
    }
}
