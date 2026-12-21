// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Intrinsics that do more than put scalars in registers for an instruction or a routine.

ghost { from Rattle.mir.specs.Meaning use intrinsic_of, operand_of };
ghost { from Rattle.x64_backend.specs.Bounds use IsNear };
ghost { from Rattle.x64_backend.specs.Emits use Emits };
ghost { from Rattle.x64_refinement.specs.Internal.Frame use local_repr };
ghost { use Rattle.x64_refinement.specs.Internal.Value as spec };
ghost { from RattleLemmas.Results use IfOk, OnOk };
ghost { from std.List use map };

use crate::codegen::Codegen;
use crate::frame::Repr;
use crate::refusal::Refusal;
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::Imm;
use assembler::{Address, AluOp, Condition, RelativeOp};
use mir::{Intrinsic, List, Local, Operand};

impl<'a> Codegen<'a> {
    /// The intrinsics that give an operand, or its bytes.
    pub fn move_value(
        &mut self,
        local: Local,
        intrinsic: &Intrinsic<'_>,
        mut operands: List<'_, Operand>,
    ) -> Result<(), Refusal>
        requires { spec.moves_value (intrinsic_of intrinsic.now) ≡ true }
        ensures {
            OnOk result (
              Emits self.old self.new (λ plan.
                spec.MoveValue plan local
                  (intrinsic_of intrinsic.now)
                  (map operand_of operands)))
        }
    {
        let first = next(&mut operands)?;

        match *intrinsic {
            Intrinsic::Select(_) => {
                let (on_true, on_false) = (next(&mut operands)?, next(&mut operands)?);
                self.load_scalar(Rdx, first)?;
                self.choose(local, on_true, on_false)?;
            }
            Intrinsic::BlackBox(_) => self.copy(local, first)?,
            Intrinsic::Transmute(..) => self.transmute(local, first)?,
            _ => unreachable!(),
        }
        Ok(())
    }

    /// Chooses by the condition in `rdx`.
    fn choose(&mut self, local: Local, on_true: Operand, on_false: Operand) -> Result<(), Refusal>
        ensures {
            OnOk result (
              Emits self.old self.new (λ plan.
                spec.ChooseAs plan
                  (local_repr plan local)
                  local
                  (operand_of on_true)
                  (operand_of on_false)))
        }
    {
        match self.frame.home(local)?.repr {
            Repr::Scalar(_) => self.choose_scalar(local, on_true, on_false)?,
            Repr::Unit | Repr::Fixed(..) | Repr::Open(_) => {
                self.choose_by_jumping(local, on_true, on_false)?
            }
        }
        Ok(())
    }

    fn choose_scalar(
        &mut self,
        local: Local,
        on_true: Operand,
        on_false: Operand,
    ) -> Result<(), Refusal>
        ensures {
            OnOk result (
              Emits self.old self.new
                (λ plan. spec.ChooseScalar plan local (operand_of on_true) (operand_of on_false)))
        }
    {
        self.load_scalar(Rax, on_true)?;
        self.load_scalar(Rcx, on_false)?;
        self.emit(Alu(AluOp::Cmp, Rdx, Imm(0)));
        self.emit(Cmov(Condition::Equal, Rax, Rcx));
        self.store_scalar(local)?;
        Ok(())
    }

    fn choose_by_jumping(
        &mut self,
        local: Local,
        on_true: Operand,
        on_false: Operand,
    ) -> Result<(), Refusal>
        ensures {
            OnOk result (
              Emits self.old self.new (λ plan.
                spec.ChooseByJumping plan local (operand_of on_true) (operand_of on_false)))
        }
    {
        let (otherwise, done) = (self.asm.new_label(), self.asm.new_label());
        let to_otherwise = otherwise.label();
        let to_done = done.label();
        self.jump_if(Rdx, Condition::Equal, Imm(0), to_otherwise);
        self.copy(local, on_true)?;
        self.asm.jump(RelativeOp::Jump, to_done);

        self.asm.bind(otherwise);
        self.copy(local, on_false)?;
        self.asm.bind(done);
        Ok(())
    }

    pub fn transmute(&mut self, local: Local, value: Operand) -> Result<(), Refusal>
        ensures {
            OnOk result
              (Emits self.old self.new (λ plan. spec.Transmute plan local (operand_of value)))
        }
    {
        let bytes = self.local_bytes(Rdi, local)?;
        self.write(bytes, value)?;
        self.read_if_scalar(local, bytes)?;
        Ok(())
    }

    /// A scalar's own bytes have to be extended.
    fn read_if_scalar(&mut self, local: Local, from: Address) -> Result<(), Refusal>
        requires { IsNear from }
        ensures {
            OnOk result (
              Emits self.old self.new
                (λ plan. spec.ReadIfScalar plan (local_repr plan local) local from))
        }
    {
        match self.local_home(local)?.repr {
            Repr::Scalar(_) => self.read(local, from)?,
            Repr::Unit | Repr::Fixed(..) | Repr::Open(_) => {}
        }
        Ok(())
    }
}

pub fn next(operands: &mut List<'_, Operand>) -> Result<Operand, Refusal>
    ensures { IfOk result λ it. operands.old ≡ it ∷ operands.new }
{
    let Some(operand) = operands.next() else {
        return Err(Refusal::IllTyped);
    };
    Ok(operand)
}
