// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Stack memory for a variable whose address is taken.

ghost { from Rattle.assembler.types use instruction-Register as Register };
ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { from Rattle.x64_backend.specs.Bounds use IsAligned };
ghost { from Rattle.x64_backend.specs.Emits use Agrees, Emits, EmitsUsing, Settles };
ghost {
  from Rattle.x64_backend.specs.Statements.Inner use
    BeginsStorage, EndsStorage, Enters, RunsStatement, with_allocation
};
ghost { from Rattle.x64_backend.specs.Labels use CanJump };
ghost { from Rattle.x64_backend.specs.Statements.Scopes use placing_from };
ghost { from Rattle.x64_refinement.specs.Internal.Frame use Plan, below, deeper };
ghost { use Rattle.x64_refinement.specs.Internal.Nesting as spec };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLanguage.Syntax use Ty as MirTy };
ghost { from RattleLemmas.Results use IfOk, OnOk };

use crate::codegen::Codegen;
use crate::frame::{Repr, at};
use crate::generic::SIZE;
use crate::refusal::Refusal;
use crate::scopes::Scopes;
use crate::statement::{After, Inner};
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Imm, Mem, Reg};
use assembler::{Address, AluOp, Register, Unbound};
use mir::{Body, Local, TermIndex, Ty};

/// The alignment of `rbp`, and of `rsp` between statements.
const STACK_ALIGN: u64 = 16;

#[derive(Clone, Copy)]
pub enum Placing {
    /// With this size and alignment.
    InFixedPart(u32, u32),
    /// With this term's layout.
    BelowRsp(TermIndex),
}

/// What to put back when storage ends.
#[derive(Drop)]
pub struct Storage {
    /// Where `rsp` was saved, if the storage is below it.
    pub(crate) saved: Option<Address>,
    /// This and the resume points are as they were outside the storage.
    pub(crate) depth: u32,
    pub(crate) resume_points: Vec<Option<Unbound>>,
}

impl<'a> Codegen<'a> {
    pub fn with_storage<'b>(
        &mut self,
        scopes: &mut Scopes,
        pointer: Local,
        ty: Ty,
        body: Body<'b>,
    ) -> Result<Inner<'a, 'b>, Refusal>
        requires { CanJump scopes.old self.old }
        ensures {
            IfOk result (
              Enters scopes.old
                (RunsStatement
                  (Mir.with_storage pointer (ty_of ty) (body_of body))
                  scopes.old self.old)
                scopes.new self.new)
        }
    {
        let placing = self.placing(ty);

        // A coroutine can't resume inside storage.
        let resume_points = self.swap_resume_points(Vec::new());
        let depth = self.depth;
        let saved = self.place_storage(scopes, pointer, placing)?;

        Ok(Inner {
            body,
            after: After::Storage(Storage {
                saved,
                depth,
                resume_points,
            }),
        })
    }

    pub fn end_storage(&mut self, scopes: &mut Scopes, storage: Storage)
        requires { (outer : _) × (scopes.old ≡ with_allocation storage.saved outer) }
        ensures ends { EndsStorage storage self.old self.new }
        ensures scopes {
            (outer : _) → scopes.old ≡ with_allocation storage.saved outer → scopes.new ≡ outer
        }
    {
        let Storage {
            saved,
            depth,
            resume_points,
        } = storage;

        self.restore_rsp(saved);
        self.free_temporaries(depth);
        self.swap_resume_points(resume_points);
        if saved.is_some() {
            scopes.pop_allocation();
        }
    }

    fn placing(&self, ty: Ty) -> Placing
        ensures aligned { IsAligned result }
        ensures value {
            (plan : Plan)
            → Agrees plan self.now
            → placing_from result ≡ spec.placing_of plan.shapes (ty_of ty)
        }
    {
        let (size, shape) = match self.repr(ty) {
            Repr::Unit | Repr::Scalar(_) => return Placing::InFixedPart(8, 8),
            Repr::Open(term) => return Placing::BelowRsp(term),
            Repr::Fixed(size, shape) => (size, shape),
        };
        let Ty::Term(term) = ty else {
            // A 128-bit integer.
            return Placing::InFixedPart(16, 16);
        };

        let align = self.layouts().layout(shape).align();
        if align > STACK_ALIGN {
            return Placing::BelowRsp(term);
        }
        if size as u64 > limits::MAX_FIXED_STORAGE_BYTES {
            return Placing::BelowRsp(term);
        }
        Placing::InFixedPart(size, align as u32)
    }

    /// Says where the old `rsp` is saved, if the storage is below it.
    fn place_storage(
        &mut self,
        scopes: &mut Scopes,
        pointer: Local,
        placing: Placing,
    ) -> Result<Option<Address>, Refusal>
        requires { IsAligned placing }
        ensures begins { IfOk result (BeginsStorage scopes.old self.old self.new pointer placing) }
        ensures scopes { IfOk result λ it. scopes.new ≡ with_allocation it scopes.old }
        ensures settles { OnOk result (Settles self.old self.new) }
    {
        match placing {
            Placing::InFixedPart(size, align) => {
                let storage = self.temporary(size, align)?;
                self.emit(Lea(Rax, storage));
                self.store_scalar(pointer)?;
                Ok(None)
            }
            Placing::BelowRsp(term) => {
                let saved = self.allocate_storage(term)?;
                self.store_scalar(pointer)?;
                scopes.push_allocation(saved);
                Ok(Some(saved))
            }
        }
    }

    /// Leaves the storage's address in `rax`, and says where the old `rsp` is saved.
    fn allocate_storage(&mut self, term: TermIndex) -> Result<Address, Refusal>
        ensures emits {
            OnOk result (
              EmitsUsing self.old self.new
                (λ plan. spec.BeginStorage plan self.old.depth (spec.below_rsp term)))
        }
        ensures depth {
            OnOk result
              ((plan : Plan) → Agrees plan self.old → self.new.depth ≡ deeper self.old.depth 8 8)
        }
        ensures address { IfOk result λ it. it ≡ below Register.Rbp (deeper self.old.depth 8 8) }
    {
        let saved = self.spill(Rsp)?;
        self.load_extent(term)?;

        self.emit(Mov(Rcx, Reg(Rsp)));
        self.emit(Alu(AluOp::Sub, Rcx, Reg(Rax)));
        self.emit(Alu(AluOp::And, Rcx, Reg(Rdx)));
        self.emit(Alu(AluOp::And, Rcx, Imm(-16)));
        self.lower_stack(Rcx);

        self.emit(Mov(Rax, Reg(Rsp)));
        Ok(saved)
    }

    /// Leaves a type's size in `rax`, and the mask that aligns it in `rdx`.
    fn load_extent(&mut self, term: TermIndex) -> Result<(), Refusal>
        ensures {
            OnOk result (
              Emits self.old self.new
                (λ plan. spec.LoadExtent plan (plan.shapes.shape (MirTy.generic term)) term))
        }
    {
        if let Some(shape) = self.layouts().shape(Ty::Term(term)) {
            let layout = self.layouts().layout(shape);
            self.load_word(Rdx, u64::MAX - layout.align().saturating_sub(1));
            self.load_word(Rax, layout.size());
            return Ok(());
        }

        self.lay_out(term)?;
        self.emit(Mov(Rdx, Imm(-1)));
        self.scale_by_align();
        self.emit(Mov(Rax, Mem(at(Rax, SIZE))));
        Ok(())
    }

    pub fn free_temporaries(&mut self, depth: u32)
        ensures { self.new ≡ record self.old { depth = depth } }
    {
        self.depth = depth;
    }
}
