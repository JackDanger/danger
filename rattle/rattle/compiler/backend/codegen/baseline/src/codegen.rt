// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The state of the pass, and what every part of it uses.

ghost { from Rattle.assembler.specs.Assembler use Is, Nothing };
ghost { from Rattle.assembler.specs.Labels use IsMade };
ghost { from Rattle.assembler.types use instruction-Register as Register };
ghost { from Rattle.limits.specs.TheConstants use MAX_OFFSET };
ghost { from Rattle.mir.specs.Meaning use operand_of, ty_of };
ghost { from Rattle.x64_backend.specs.Bounds use IsSmall, height };
ghost { from Rattle.x64_backend.specs.Frames.Currents use IsCurrentRepr };
ghost {
  from Rattle.x64_backend.specs.Emits use
    Adds, Agrees, Emits, EmitsUsing, HasKey, HasSignatures, is_key
};
ghost { from Rattle.x64_backend.specs.Inputs use AreAllMarked, IsPlanOf };
ghost { from Rattle.x64_backend.specs.Meaning use repr_from };
ghost { from Rattle.x64_backend.types use frame-Repr as Repr };
ghost { use Rattle.x64_refinement.specs.Internal.Codegen as spec };
ghost {
  from Rattle.x64_refinement.specs.Internal.Frame use
    Plan, below, deeper, home, homes_depth, is_kept, local_repr, repr_of
};
ghost { from RattleLemmas.Results use IfOk, OnOk };
ghost { from std.List use map };

use crate::frame::{Frame, Home, Repr, Scalar, at_depth, deeper};
use crate::generic::OwnTable;
use crate::generic::pools::Pools;
use crate::refusal::Refusal;
use crate::scopes::terms::Terms;
use crate::signature::{Passing, Signatures};
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Imm, Mem, Reg};
use assembler::{
    Address, AluOp, Assembler, Condition, Instruction, Label, Register, RelativeOp, Source,
    Unbound, Width,
};
use base::ItemId;
use layout::Layouts;
use limits::MAX_OFFSET;
use mir::{Function, Local, Operand, Ty};
use object::{Runtime, Symbol};

#[derive(Drop)]
pub struct Codegen<'a> {
    /// The function's.
    pub(crate) id: ItemId,
    pub(crate) signatures: &'a Signatures<'a>,
    pub(crate) frame: Frame<'a>,
    pub(crate) pools: Pools,
    pub(crate) result: Passing,
    pub(crate) returned: Repr,
    /// Whether to refuse a form that the proof doesn't cover yet.
    pub(crate) proved_only: bool,
    pub(crate) generics: Terms<'a>,
    /// The bytes below `rbp` that are kept for homes, if the function has a scope with more.
    pub(crate) room: u32,
    /// A local that only carries a variant to a switch, so that the frame doesn't hold it.
    pub(crate) key: Option<Local>,
    /// Whether some local's value is built where it goes.
    pub(crate) places: bool,
    pub(crate) parameters: usize,

    pub(crate) asm: Assembler,

    /// Where a coroutine resumes, for each of MIR's labels that is still to come.
    pub(crate) resume_points: Vec<Option<Unbound>>,
    /// The bytes below `rbp` that are in use.
    pub(crate) depth: u32,

    // What the code so far needs from the prologue.
    pub(crate) greatest_depth: u32,
    pub(crate) table: OwnTable,
}

/// What an attempt to compile a function knows of it beforehand.
#[derive(Clone, Copy)]
pub struct Way<'p> {
    pub room: u32,
    pub key: Option<Local>,
    /// Marks the locals to build where they go, and the parameters to leave where they are.
    pub placed: &'p [bool],
    /// No local is large, or has its layout in a table.
    pub is_small: bool,
}

/// Whether any local is marked. A frame with scopes or spares has to hold them all.
fn may_place(placed: &[bool], room: u32, frame: &Frame<'_>) -> Result<bool, Refusal>
    ensures { OnOk result ((placed.now ≡ []) ⊎ ((room ≡ 0) × (frame.now.spare ≡ []))) }
{
    if placed.is_empty() {
        return Ok(false);
    }
    if room > 0 {
        return Err(Refusal::Unsupported);
    }
    if frame.has_spares() {
        return Err(Refusal::Unsupported);
    }
    Ok(true)
}

impl<'a> Codegen<'a> {
    pub fn new(
        id: ItemId,
        function: &'a Function<'a>,
        layouts: &'a Layouts<'a>,
        signatures: &'a Signatures<'a>,
        proved_only: bool,
        asm: Assembler,
        homes: Vec<Home>,
        way: Way<'_>,
        table: OwnTable,
    ) -> Result<Codegen<'a>, Refusal>
        ensures agrees {
            IfOk result λ it. (plan : Plan)
              → IsPlanOf plan function.now layouts.now
              → plan.spare ≡ map ty_of it.frame.spare
              → HasSignatures plan signatures.now
              → proved_only ≡ true
              → plan.room ≡ way.room
              → HasKey plan way.key
              → AreAllMarked plan way.placed.now
              → Agrees plan it × (it.depth ≡ homes_depth plan)
        }
        ensures placed {
            IfOk result
              λ it. (way.placed.now ≡ []) ⊎ ((way.room ≡ 0) × (it.frame.spare ≡ []))
        }
        ensures has_id { IfOk result λ it. it.id ≡ id }
        ensures state {
            IfOk result λ it.
              (it.asm ≡ asm)
              × (it.resume_points ≡ [])
              × (it.greatest_depth ≡ it.depth)
              × (it.proved_only ≡ proved_only)
        }
    {
        let frame = Frame::new(function, layouts, homes, way.placed)?;
        let places = may_place(way.placed, way.room, &frame)?;
        let pools = Pools::new(&frame, function.parameters.len(), way.room)?;
        let size = frame.size();
        let depth = size.max(way.room);
        let returned = Repr::of(function.result, layouts);

        Ok(Codegen {
            id,
            signatures,
            frame,
            pools,
            result: Passing::of_result(returned),
            generics: Terms::of(&function.generics),
            returned,
            room: way.room,
            key: way.key,
            places,
            parameters: function.parameters.len(),
            proved_only,
            asm,
            resume_points: Vec::new(),
            depth,
            greatest_depth: depth,
            table,
        })
    }

    #[inline]
    pub fn layouts(&self) -> &'a Layouts<'a>
        ensures { result.now ≡ self.now.frame.layouts }
    {
        self.frame.layouts()
    }

    /// Comes before code that the proof doesn't cover yet.
    pub fn unproved(&self) -> Result<(), Refusal>
        ensures { OnOk result (self.now.proved_only ≡ false) }
    {
        if self.proved_only {
            return Err(Refusal::Unproved);
        }
        Ok(())
    }

    #[inline(always)]
    pub fn emit(&mut self, instruction: Instruction)
        ensures { Adds self.old self.new (Is instruction) }
    {
        self.asm.emit(instruction);
    }

    pub fn store(&mut self, to: Address, from: Register)
        ensures { Adds self.old self.new (spec.StoreWord to from) }
    {
        self.emit(Store(Width::Bits64, to, from));
    }

    pub fn jump_if(&mut self, left: Register, condition: Condition, right: Source, label: Label)
        requires { IsMade self.old.asm label }
        ensures { Adds self.old self.new (spec.JumpWhen left condition right label) }
    {
        self.emit(Alu(AluOp::Cmp, left, right));
        self.asm.jump(RelativeOp::JumpIf(condition), label);
    }

    pub fn call_runtime(&mut self, routine: Runtime)
        ensures { Adds self.old self.new (spec.CallRuntime routine) }
    {
        self.asm.refer(RelativeOp::Call, Symbol::Runtime(routine));
    }

    /// Moves `rsp` down to an address, or aborts. It tests first, so that a signal's handler never
    /// runs far off the stack.
    pub fn lower_stack(&mut self, to: Register)
        ensures { Adds self.old self.new (spec.LowerStack to) }
    {
        self.emit(Alu(AluOp::Cmp, to, Reg(R15)));
        self.asm.refer(
            RelativeOp::JumpIf(Condition::Less),
            Symbol::Runtime(Runtime::Overflow),
        );
        self.emit(Mov(Rsp, Reg(to)));
    }

    /// Aborts if `rsp` is below the stack's limit. The comparison is signed, as the address
    /// may have wrapped below zero.
    pub fn check_stack(&mut self)
        ensures { Adds self.old self.new (spec.CheckStack) }
    {
        self.emit(Alu(AluOp::Cmp, Rsp, Reg(R15)));
        self.asm.refer(
            RelativeOp::JumpIf(Condition::Less),
            Symbol::Runtime(Runtime::Overflow),
        );
    }

    /// Takes part of the frame until the current statement ends.
    pub fn temporary(&mut self, size: u32, align: u32) -> Result<Address, Refusal>
        requires { 0 < align }
        ensures emits {
            OnOk result (
              EmitsUsing self.old self.new
                (λ plan. spec.Using plan (deeper self.old.depth size align) Nothing))
        }
        ensures depth { OnOk result (self.new.depth ≡ deeper self.old.depth size align) }
        ensures fits { OnOk result (self.new.depth ≤ MAX_OFFSET) }
        ensures address { IfOk result λ it. it ≡ below Register.Rbp self.new.depth }
        ensures height { IfOk result λ it. height it ≡ 0 }
        ensures frame { self.new.frame ≡ self.old.frame }
    {
        self.depth = deeper(self.depth, size, align)?;
        self.greatest_depth = self.greatest_depth.max(self.depth);
        Ok(at_depth(self.depth))
    }

    pub fn spill(&mut self, register: Register) -> Result<Address, Refusal>
        ensures emits {
            OnOk result
              (EmitsUsing self.old self.new (λ plan. spec.Spill plan self.old.depth register))
        }
        ensures depth { OnOk result (self.new.depth ≡ deeper self.old.depth 8 8) }
        ensures address { IfOk result λ it. it ≡ below Register.Rbp self.new.depth }
        ensures height { IfOk result λ it. height it ≡ 0 }
    {
        let address = self.temporary(8, 8)?;
        self.store(address, register);
        Ok(address)
    }

    #[inline(always)]
    pub fn repr(&self, ty: Ty) -> Repr
        ensures small { IsSmall result }
        ensures current { IsCurrentRepr self.now.frame.layouts result }
        ensures value {
            (plan : Plan) → Agrees plan self.now → repr_from result ≡ repr_of plan.shapes (ty_of ty)
        }
    {
        Repr::of(ty, self.layouts())
    }

    #[inline(always)]
    pub fn scalar(&self, ty: Ty) -> Result<Scalar, Refusal>
        ensures {
            IfOk result λ it. (plan : Plan)
              → Agrees plan self.now
              → repr_from (Repr.Scalar it) ≡ repr_of plan.shapes (ty_of ty)
        }
    {
        Ok(self.repr(ty).expect_scalar()?)
    }

    #[inline(always)]
    pub fn operand_repr(&self, operand: Operand) -> Result<Repr, Refusal>
        ensures small { IfOk result IsSmall }
        ensures current { IfOk result (IsCurrentRepr self.now.frame.layouts) }
        ensures value {
            IfOk result λ it. (plan : Plan)
              → Agrees plan self.now
              → repr_from it ≡ spec.operand_repr plan (operand_of operand)
        }
    {
        match operand {
            Operand::Copy(local) => Ok(self.frame.home(local)?.repr),
            Operand::Constant(ty, _) | Operand::WideConstant(ty, _) => Ok(self.repr(ty)),
        }
    }

    /// Where an instruction can read a word. One that is too large goes in `scratch` first.
    pub fn word(&mut self, word: u64, scratch: Register) -> Source
        ensures adds { Adds self.old self.new (spec.PrepareWord word scratch) }
        ensures source { result ≡ spec.word_source word scratch }
    {
        if word < 1 << 31 {
            Imm(word as i32)
        } else if word > u64::MAX - (1 << 31) {
            Imm(-((u64::MAX - word) as i32) - 1)
        } else {
            self.emit(MovAbs(scratch, word));
            Reg(scratch)
        }
    }

    pub fn load_word(&mut self, to: Register, word: u64)
        ensures { Adds self.old self.new (spec.LoadWord to word) }
    {
        if let Imm(small) = self.word(word, to) {
            self.emit(Mov(to, Imm(small)));
        }
    }

    /// Where an instruction can read a scalar operand.
    pub fn source(&mut self, operand: Operand, scratch: Register) -> Result<Source, Refusal>
        ensures emits {
            OnOk result (
              Emits self.old self.new
                (λ plan. spec.PrepareSource plan (operand_of operand) scratch))
        }
        ensures source {
            IfOk result λ it. (plan : Plan)
              → Agrees plan self.old
              → it ≡ spec.operand_source plan (operand_of operand) scratch
        }
    {
        match operand {
            Operand::Copy(local) => Ok(Mem(self.readable_home(local)?)),
            Operand::WideConstant(..) => Err(Refusal::IllTyped),
            Operand::Constant(ty, bits) => {
                let word = self.scalar(ty)?.extended(bits);
                Ok(self.word(word, scratch))
            }
        }
    }

    pub fn load_scalar(&mut self, to: Register, operand: Operand) -> Result<(), Refusal>
        ensures emits {
            OnOk result
              (Emits self.old self.new (λ plan. spec.LoadScalar plan to (operand_of operand)))
        }
        ensures frame { self.new.frame ≡ self.old.frame }
    {
        match operand {
            Operand::Copy(local) => self.emit(Mov(to, Mem(self.readable_home(local)?))),
            Operand::Constant(ty, bits) => self.load_word(to, self.scalar(ty)?.extended(bits)),
            Operand::WideConstant(..) => return Err(Refusal::IllTyped),
        }
        Ok(())
    }

    /// Assigns `rax` to a local.
    pub fn store_scalar(&mut self, local: Local) -> Result<(), Refusal>
        ensures { OnOk result (Emits self.old self.new (λ plan. spec.StoreScalar plan local)) }
    {
        let home = self.scalar_home(local)?;
        self.store(home, Rax);
        Ok(())
    }

    #[inline(always)]
    pub fn readable_home(&self, local: Local) -> Result<Address, Refusal>
        ensures {
            IfOk result λ it. (plan : Plan)
              → Agrees plan self.now
              → (it ≡ home plan local) × spec.IsReadable plan local
        }
    {
        self.expect_no_key(local)?;
        Ok(self.scalar_home(local)?)
    }

    pub fn expect_kept(&self, local: Local) -> Result<(), Refusal>
        ensures { OnOk result ((plan : Plan) → Agrees plan self.now → is_kept plan local ≡ true) }
    {
        self.expect_no_key(local)?;
        self.local_home(local)?;
        Ok(())
    }

    /// Only the switch after an assignment to the key may use it.
    #[inline(always)]
    fn expect_no_key(&self, local: Local) -> Result<(), Refusal>
        ensures { OnOk result (is_key self.now.key local ≡ false) }
    {
        match self.key {
            Some(key) if key == local => Err(Refusal::Unsupported),
            _ => Ok(()),
        }
    }

    #[inline(always)]
    fn scalar_home(&self, local: Local) -> Result<Address, Refusal>
        ensures {
            IfOk result λ it. (plan : Plan)
              → Agrees plan self.now
              → (it ≡ home plan local) × spec.IsScalar (local_repr plan local)
        }
    {
        let home = self.local_home(local)?;
        home.repr.expect_scalar()?;
        Ok(home.address)
    }
}
