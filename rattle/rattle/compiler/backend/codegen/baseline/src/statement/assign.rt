// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Assignments.

ghost { from Rattle.assembler.specs.Assembler use ◌▹◌ };
ghost {
  from Rattle.mir.specs.Meaning use
    binary_op_of, generic_arg_of, operand_of, rvalue_of, ty_of, unary_op_of
};
ghost { from Rattle.x64_backend.specs.Emits use Agrees, Emits, EmitsUsing };
ghost { from Rattle.x64_backend.specs.Statements.Forms use gives_scalar, is_arithmetic, saturates };
ghost { from Rattle.x64_backend.specs.Statements.Measurements use measurement_from };
ghost { use Rattle.x64_refinement.specs.Internal.Assign as spec };
ghost { from Rattle.x64_refinement.specs.Internal.Codegen use StoreScalar };
ghost { from Rattle.x64_refinement.specs.Internal.Forms use const_form };
ghost { from Rattle.x64_refinement.specs.Internal.Frame use Plan };
ghost {
  from Rattle.x64_refinement.specs.Internal.Generic use
    CompareTables, ConstValue, LoadLiteral, Measure, MeasureFrom, MeasureTable, ReadConst
};
ghost {
  from Rattle.x64_refinement.specs.Internal.Number.Scalar use
    BinaryValue, CastValue, TruncatedValue, UnaryValue
};
ghost { from Rattle.x64_refinement.specs.Internal.Value use Copy, WriteLocal };
ghost { from RattleLemmas.Results use OnOk };
ghost { from std.Option use some };

use crate::codegen::Codegen;
use crate::frame::{Repr, at, shape_or_term};
use crate::generic::{CONST_VALUE, SIZE};
use crate::long::bits::long_unary;
use crate::place::open::{Form, form_for};
use crate::place::{extract, variant_at, variant_of};
use crate::refusal::Refusal;
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::RelativeOp::LoadAddress;
use assembler::Source::{Mem, Reg};
use assembler::{AluOp, Condition};
use mir::{BinaryOp, GenericArg, Local, Operand, Rvalue, TermIndex, Ty, UnaryOp};
use object::Symbol;

#[derive(Clone, Copy)]
pub enum Measurement {
    Size,
    Align,
}

impl<'a> Codegen<'a> {
    pub fn assign(&mut self, local: Local, rvalue: Rvalue<'_>) -> Result<(), Refusal>
        ensures {
            OnOk result (
              EmitsUsing self.old self.new
                (λ plan. spec.AssignCode plan self.old.depth local (rvalue_of rvalue)))
        }
    {
        if self.needs_long(&rvalue) {
            assign_long(self, local, rvalue)?;
            return Ok(());
        }

        match rvalue {
            Rvalue::Operand(operand) => self.copy(local, operand)?,
            Rvalue::Construct(_, variant, fields) => self.construct(local, variant, fields)?,
            Rvalue::Extract(operand, variant, index) => {
                extract(self, local, operand, variant, index)?
            }
            Rvalue::Intrinsic(intrinsic, operands) => self.intrinsic(local, intrinsic, operands)?,
            Rvalue::Load(place) => self.load_place(local, place)?,
            Rvalue::FunctionPointer(function) => {
                self.descriptor(function)?;
                self.store_scalar(local)?;
            }
            other => self.assign_scalar(local, other)?,
        }
        Ok(())
    }

    fn assign_scalar(&mut self, local: Local, rvalue: Rvalue<'_>) -> Result<(), Refusal>
        requires form { gives_scalar rvalue ≡ true }
        requires size {
            (plan : Plan) → Agrees plan self.old → spec.needs_long plan (rvalue_of rvalue) ≡ false
        }
        ensures {
            OnOk result (
              EmitsUsing self.old self.new
                (λ plan. spec.AssignCode plan self.old.depth local (rvalue_of rvalue)))
        }
    {
        self.scalar_value(rvalue)?;
        self.store_scalar(local)?;
        Ok(())
    }

    /// Whether it is computed in 128 bits.
    pub fn needs_long(&self, rvalue: &Rvalue<'_>) -> bool
        ensures if_so { result ≡ true → is_arithmetic rvalue.now ≡ true }
        ensures if_not { result ≡ false → saturates rvalue.now ≡ false }
        ensures is {
            (plan : Plan)
            → Agrees plan self.now
            → result ≡ spec.needs_long plan (rvalue_of rvalue.now)
        }
    {
        match *rvalue {
            Rvalue::SaturatingCast(..) => true,
            Rvalue::Unary(_, ty, _) | Rvalue::Binary(_, ty, _, _) => self.is_long(ty),
            Rvalue::Cast(from, to, _)
            | Rvalue::TruncatingCast(from, to, _)
            | Rvalue::RoundingCast(_, from, to, _) => self.is_long(from) || self.is_long(to),
            _ => false,
        }
    }

    /// Leaves such a value in `rdx:rax`.
    pub fn long_value(&mut self, rvalue: Rvalue<'_>) -> Result<(), Refusal>
        requires { is_arithmetic rvalue ≡ true }
        ensures {
            OnOk result (
              EmitsUsing self.old self.new
                (λ plan. spec.LongValue plan self.old.depth (rvalue_of rvalue)))
        }
    {
        match rvalue {
            Rvalue::SaturatingCast(_, to, operand) => {
                self.saturating_cast(operand, self.repr(to))?
            }
            Rvalue::Unary(op, _, operand) => long_unary(self, op, operand)?,
            Rvalue::Binary(op, ty, left, right) => {
                self.any_binary(op, self.repr(ty), left, right)?
            }
            Rvalue::Cast(_, to, operand)
            | Rvalue::TruncatingCast(_, to, operand)
            | Rvalue::RoundingCast(_, _, to, operand) => self.long_cast(operand, self.repr(to))?,
            _ => unreachable!(),
        }
        Ok(())
    }

    /// Leaves a scalar in `rax`.
    pub fn scalar_value<level l>(&mut self, rvalue: Rvalue<'_>) -> Result<(), Refusal>
    where
        l >= 1,
        logic l
        requires { gives_scalar rvalue ≡ true }
        ensures emits {
            OnOk result (
              EmitsUsing self.old self.new
                (λ plan. spec.ValueCode plan self.old.depth (rvalue_of rvalue)))
        }
        ensures is_stored {
            OnOk result (
              (plan : Plan) (local : ℕ)
              → spec.needs_long plan (rvalue_of rvalue) ≡ false
              → spec.AssignCode plan self.old.depth local (rvalue_of rvalue) ≡ (
                  spec.ValueCode plan self.old.depth (rvalue_of rvalue)
                  ▹ StoreScalar plan local))
        }
    {
        match rvalue {
            Rvalue::Unary(op, ty, operand) => self.unary_value(op, ty, operand)?,
            Rvalue::Binary(op, ty, left, right) => self.binary_value(op, ty, left, right)?,
            Rvalue::MulAdd(_, ty, a, b, c) => self.mul_add(self.scalar(ty)?, a, b, c)?,

            Rvalue::Cast(from, to, operand) | Rvalue::RoundingCast(_, from, to, operand) => {
                self.cast_value(from, to, operand)?
            }
            Rvalue::TruncatingCast(from, to, operand) => self.truncated_value(from, to, operand)?,
            Rvalue::BitCast(_, _, operand) | Rvalue::ChooseBits(_, operand) => {
                self.load_scalar(Rax, operand)?
            }

            Rvalue::VariantOf(operand) => variant_of(self, operand)?,
            Rvalue::VariantAt(place) => variant_at(self, place)?,
            Rvalue::AddressOf(place) => self.address_of_place(place)?,

            Rvalue::SizeOf(ty) => self.measure(ty, Measurement::Size)?,
            Rvalue::AlignOf(ty) => self.measure(ty, Measurement::Align)?,
            Rvalue::SizeFrom(ty) => self.measure_from(ty, Measurement::Size)?,
            Rvalue::AlignFrom(ty) => self.measure_from(ty, Measurement::Align)?,
            Rvalue::ConstValue(term) => self.const_value(term)?,
            Rvalue::IsSame(left, right) => self.compare_tables(left, right)?,

            Rvalue::TablePointer(term) => self.load_vtable(term)?,
            Rvalue::CFunctionPointer(id) => self.asm.refer(LoadAddress(Rax), Symbol::Function(id)),
            Rvalue::StaticPointer(id) => self.asm.refer(LoadAddress(Rax), Symbol::Static(id)),
            Rvalue::ThreadLocalPointer(id) => {
                self.asm.refer(LoadAddress(Rax), Symbol::ThreadLocal(id));
                self.emit(Alu(AluOp::Add, Rax, Reg(R14)));
            }
            _ => unreachable!(),
        }
        Ok(())
    }

    fn unary_value(&mut self, op: UnaryOp, ty: Ty, operand: Operand) -> Result<(), Refusal>
        ensures {
            OnOk result (
              Emits self.old self.new
                (λ plan. UnaryValue plan (unary_op_of op) (ty_of ty) (operand_of operand)))
        }
    {
        let scalar = self.scalar(ty)?;

        self.load_scalar(Rax, operand)?;
        self.unary(op, scalar)?;
        Ok(())
    }

    fn binary_value(
        &mut self,
        op: BinaryOp,
        ty: Ty,
        left: Operand,
        right: Operand,
    ) -> Result<(), Refusal>
        ensures {
            OnOk result (
              Emits self.old self.new (λ plan.
                BinaryValue plan (binary_op_of op) (ty_of ty) (operand_of left) (operand_of right)))
        }
    {
        let scalar = self.scalar(ty)?;

        self.load_scalar(Rax, left)?;
        self.binary(op, scalar, right)?;
        Ok(())
    }

    fn cast_value(&mut self, from: Ty, to: Ty, operand: Operand) -> Result<(), Refusal>
        ensures {
            OnOk result (
              Emits self.old self.new
                (λ plan. CastValue plan (ty_of from) (ty_of to) (operand_of operand)))
        }
    {
        let (source, target) = (self.scalar(from)?, self.scalar(to)?);

        self.load_scalar(Rax, operand)?;
        self.convert(source, target);
        Ok(())
    }

    fn truncated_value(&mut self, from: Ty, to: Ty, operand: Operand) -> Result<(), Refusal>
        ensures {
            OnOk result (
              Emits self.old self.new
                (λ plan. TruncatedValue plan (ty_of from) (ty_of to) (operand_of operand)))
        }
    {
        let (source, target) = (self.scalar(from)?, self.scalar(to)?);

        self.load_scalar(Rax, operand)?;
        self.convert(source, target);
        self.extend(target);
        Ok(())
    }

    /// Tables are interned, so this compares their addresses.
    fn compare_tables(&mut self, left: GenericArg, right: GenericArg) -> Result<(), Refusal>
        ensures {
            OnOk result (
              EmitsUsing self.old self.new (λ plan.
                CompareTables plan self.old.depth (generic_arg_of left) (generic_arg_of right)))
        }
    {
        self.load_witness(left)?;
        let saved = self.spill(Rax)?;
        self.load_witness(right)?;
        self.compare(Condition::Equal, Mem(saved));
        Ok(())
    }

    pub fn copy(&mut self, local: Local, operand: Operand) -> Result<(), Refusal>
        ensures {
            OnOk result (Emits self.old self.new (λ plan. Copy plan local (operand_of operand)))
        }
    {
        match self.frame.home(local)?.repr {
            Repr::Scalar(_) => {
                self.load_scalar(Rax, operand)?;
                self.store_scalar(local)?;
            }
            Repr::Unit | Repr::Fixed(..) | Repr::Open(_) => self.write_local(local, operand)?,
        }
        Ok(())
    }

    fn write_local(&mut self, local: Local, operand: Operand) -> Result<(), Refusal>
        ensures {
            OnOk result
              (Emits self.old self.new (λ plan. WriteLocal plan local (operand_of operand)))
        }
    {
        let to = self.local_bytes(Rdi, local)?;
        self.write_any(to, operand)?;
        Ok(())
    }

    fn measure(&mut self, ty: Ty, which: Measurement) -> Result<(), Refusal>
        ensures {
            OnOk result
              (Emits self.old self.new (λ plan. Measure plan (ty_of ty) (measurement_from which)))
        }
    {
        match shape_or_term(ty, self.layouts()) {
            Ok(shape) => {
                let layout = self.layouts().layout(shape);
                match which {
                    Measurement::Size => self.load_word(Rax, layout.size()),
                    Measurement::Align => self.load_word(Rax, layout.align()),
                }
            }
            Err(term) => self.measure_table(GenericArg::Known(term), which)?,
        }
        Ok(())
    }

    fn measure_from(&mut self, ty: GenericArg, which: Measurement) -> Result<(), Refusal>
        ensures {
            OnOk result (
              Emits self.old self.new
                (λ plan. MeasureFrom plan (generic_arg_of ty) (measurement_from which)))
        }
    {
        match ty {
            GenericArg::Known(term) => Ok(self.measure(Ty::Term(term), which)?),
            GenericArg::FromTable(_) => Ok(self.measure_table(ty, which)?),
            GenericArg::TablePart(_, _) => Ok(self.measure_table(ty, which)?),
        }
    }

    fn const_value(&mut self, term: TermIndex) -> Result<(), Refusal>
        ensures { OnOk result (Emits self.old self.new (λ plan. ConstValue plan term)) }
    {
        if let Form::Const(value) = form_for(&self.generics, term, 0) {
            self.load_literal(value);
            return Ok(());
        }
        Ok(self.read_const(term)?)
    }

    fn load_literal(&mut self, value: u64)
        ensures { Emits self.old self.new (λ plan. LoadLiteral plan (some (const_form value))) }
    {
        self.load_word(Rax, value);
    }

    fn read_const(&mut self, term: TermIndex) -> Result<(), Refusal>
        ensures { OnOk result (Emits self.old self.new (λ plan. ReadConst plan term)) }
    {
        self.load_table(Rax, term)?;
        self.emit(Mov(Rax, Mem(at(Rax, CONST_VALUE))));
        Ok(())
    }

    fn measure_table(&mut self, ty: GenericArg, which: Measurement) -> Result<(), Refusal>
        ensures {
            OnOk result (
              Emits self.old self.new
                (λ plan. MeasureTable plan (generic_arg_of ty) (measurement_from which)))
        }
    {
        self.type_of(ty)?;

        match which {
            Measurement::Size => self.emit(Mov(Rax, Mem(at(Rax, SIZE)))),
            Measurement::Align => {
                self.load_word(Rdx, 1);
                self.scale_by_align();
                self.emit(Mov(Rax, Reg(Rdx)));
            }
        }
        Ok(())
    }
}

fn assign_long(pass: &mut Codegen<'_>, local: Local, rvalue: Rvalue<'_>) -> Result<(), Refusal>
    requires form { is_arithmetic rvalue ≡ true }
    requires size {
        (plan : Plan) → Agrees plan pass.old → spec.needs_long plan (rvalue_of rvalue) ≡ true
    }
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new
            (λ plan. spec.AssignCode plan pass.old.depth local (rvalue_of rvalue)))
    }
{
    pass.long_value(rvalue)?;
    pass.store_long(local)?;
    Ok(())
}
