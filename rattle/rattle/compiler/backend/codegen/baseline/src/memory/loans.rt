// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Parameters that are read where the caller has them.

ghost { from Rattle.mir.specs.Meaning use operand_of };
ghost { from Rattle.x64_backend.specs.Bounds use IsNear, IsSmall, height };
ghost { from Rattle.x64_backend.specs.Frames.Currents use IsCurrentRepr };
ghost { from Rattle.x64_backend.specs.Emits use Agrees, Emits };
ghost { from Rattle.x64_backend.specs.Meaning use repr_from };
ghost { use Rattle.x64_refinement.specs.Internal.Codegen as spec };
ghost {
  from Rattle.x64_refinement.specs.Internal.Frame use
    Plan, home, is_kept, is_lent, local_repr, no_repr, passing_of, source_repr, type_repr
};
ghost { from RattleLemmas.Options use MatchOption };
ghost { from RattleLemmas.Results use IfOk, OnOk };

use crate::codegen::Codegen;
use crate::frame::{Home, Repr, at};
use crate::refusal::Refusal;
use assembler::Instruction::Mov;
use assembler::Register::Rsi;
use assembler::Source::Mem;
use assembler::{Address, Register};
use mir::{Local, Operand};

impl<'a> Codegen<'a> {
    /// The home that holds the address of such a parameter.
    #[inline(always)]
    pub fn loan(&self, local: Local) -> Option<Home>
        ensures found {
            MatchOption result
              ((plan : Plan)
                → Agrees plan self.now
                → (is_lent plan local ≡ false) × (source_repr plan local ≡ local_repr plan local))
              λ it. (plan : Plan)
                → Agrees plan self.now
                → (is_lent plan local ≡ true)
                  × (it.address ≡ home plan local)
                  × (repr_from it.repr ≡ type_repr plan local)
                  × (local_repr plan local ≡ no_repr)
                  × (source_repr plan local ≡ type_repr plan local)
        }
    {
        if local as usize >= self.parameters {
            return None;
        }
        let Some(home) = self.frame.find(local) else {
            return None;
        };
        if home.is_away { Some(home) } else { None }
    }

    pub fn expect_unlent(&self, local: Local) -> Result<(), Refusal>
        ensures { OnOk result ((plan : Plan) → Agrees plan self.now → is_lent plan local ≡ false) }
    {
        match self.loan(local) {
            Some(_) => Err(Refusal::Unsupported),
            None => Ok(()),
        }
    }

    pub fn expect_there(&self, local: Local) -> Result<(), Refusal>
        ensures {
            OnOk result (
              (plan : Plan)
              → Agrees plan self.now
              → (is_kept plan local || is_lent plan local) ≡ true)
        }
    {
        if let Some(_) = self.loan(local) {
            return Ok(());
        }
        self.expect_kept(local)?;
        Ok(())
    }

    #[inline(always)]
    pub fn source_repr(&self, local: Local) -> Result<Repr, Refusal>
        ensures small { IfOk result IsSmall }
        ensures current { IfOk result (IsCurrentRepr self.now.frame.layouts) }
        ensures value {
            IfOk result
              λ it. (plan : Plan) → Agrees plan self.now → repr_from it ≡ source_repr plan local
        }
    {
        if let Some(_) = self.loan(local) {
            return Ok(self.type_repr(local)?);
        }
        Ok(self.operand_repr(Operand::Copy(local))?)
    }

    pub fn argument_repr(&self, argument: Operand) -> Result<Repr, Refusal>
        ensures value {
            IfOk result λ it. (plan : Plan)
              → Agrees plan self.now
              → repr_from it ≡ spec.argument_repr plan (operand_of argument)
        }
        ensures passing {
            IfOk result λ it. (plan : Plan)
              → Agrees plan self.now
              → passing_of (repr_from it)
                ≡ passing_of (spec.operand_repr plan (operand_of argument))
        }
    {
        match argument {
            Operand::Copy(local) => Ok(self.source_repr(local)?),
            Operand::Constant(..) | Operand::WideConstant(..) => Ok(self.operand_repr(argument)?),
        }
    }

    /// Where a local's value can be read.
    pub fn source_bytes(&mut self, scratch: Register, local: Local) -> Result<Address, Refusal>
        ensures emits {
            OnOk result (Emits self.old self.new (λ plan. spec.FindSource plan scratch local))
        }
        ensures address {
            IfOk result λ it.
              (plan : Plan) → Agrees plan self.old → it ≡ spec.source_address plan scratch local
        }
        ensures height { IfOk result λ it. height it ≡ 0 }
        ensures frame { self.new.frame ≡ self.old.frame }
    {
        let Some(home) = self.loan(local) else {
            return Ok(self.local_bytes(scratch, local)?);
        };
        self.emit(Mov(scratch, Mem(home.address)));
        Ok(at(scratch, 0))
    }

    pub fn write_any(&mut self, to: Address, operand: Operand) -> Result<(), Refusal>
        requires { IsNear to }
        ensures {
            OnOk result
              (Emits self.old self.new (λ plan. spec.WriteAny plan to (operand_of operand)))
        }
    {
        if let Operand::Copy(local) = operand
            && let Some(home) = self.loan(local)
        {
            self.emit(Mov(Rsi, Mem(home.address)));
            self.copy_loan(home.repr, to)?;
            return Ok(());
        }
        self.write(to, operand)?;
        Ok(())
    }

    fn copy_loan(&mut self, repr: Repr, to: Address) -> Result<(), Refusal>
        requires { IsNear to × IsSmall repr }
        ensures {
            OnOk result (Emits self.old self.new (λ plan. spec.CopyLoan plan (repr_from repr) to))
        }
    {
        match repr {
            Repr::Fixed(size, _) => self.copy_fixed(to, at(Rsi, 0), size),
            Repr::Open(term) => self.copy_open(to, at(Rsi, 0), term)?,
            Repr::Unit | Repr::Scalar(_) => return Err(Refusal::IllTyped),
        }
        Ok(())
    }
}
