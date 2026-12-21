// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Drops the assignments that nothing needs, and joins `t = e; x = t` into `x = e`.

ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Meaning use rvalue_of, vector_op_of };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use
    HasTypes, IsTyped, IsTypedDraft, StaysTyped, keeps_terms
};
ghost { from Rattle.mir_optimizer.specs.Locals.Census use JoinBelow, fate_in };
ghost { from Rattle.mir_optimizer.specs.Copies use Grows, KeepsHeader, itself };
ghost { from Rattle.mir_optimizer.specs.Propagating.Facts use Every };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Scoping use
    IsScoped, RvalueNames, StaysScoped, below, fixed_scope
};
ghost {
  from Rattle.mir_optimizer.specs.Locals.Sweeping use
    copies_joined, is_dropped, is_dropped_vector, receiver, sweeping, sweeps
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Taming use IsTame, StaysTame };
ghost { from Rattle.mir_optimizer.specs.Terms use KeepsItems, Learns, count_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use Rewrites, Wrote };
ghost { from RattleMirOptimizer.Copying use Copies };

mod census;
mod contents;
mod usages;

use crate::draft::Draft;
use crate::table::Table;
use crate::terms::Terms;
use crate::uses::{is_removable, is_removable_vector};
use crate::walk::{Nesting, Rewriter, TOP, rewrite};
use crate::writer::Writer;
use census::fates;
pub use contents::Contents;
use contents::Inventory;
use mir::{Body, Local, Operand, Rvalue, Statement, Ty, VectorOp};
use std::mem::swap;
use usages::Fate;

/// Says what the body had in it.
pub fn sweep(body: Body<'_>, draft: &mut Draft<'_>, out: &mut Writer) -> Contents
    requires names { IsScoped (length draft.old.locals) (body_of body) }
    requires tame { IsTame 0 (body_of body) }
    requires typed { IsTypedDraft draft.old (body_of body) }
    ensures header { KeepsHeader draft.old draft.new × (draft.new.locals ≡ draft.old.locals) }
    ensures body {
        Grows draft.old draft.new λ host.
          (is_dead : ℕ → Bool) × Wrote out.old out.new
            (Copies host (itself host draft.old.locals is_dead) 0 (body_of body))
    }
    ensures items { KeepsItems draft.old.terms draft.new.terms }
    ensures scoped { StaysScoped out.old out.new (length draft.new.locals) }
    ensures tame { StaysTame out.old out.new 0 }
    ensures grows { length draft.old.locals ≤ length draft.new.locals }
    ensures types { HasTypes draft.new }
    ensures typed { StaysTyped out.old out.new (count_of draft.new.terms) }
{
    let fates = fates(body.clone(), &draft.locals, &mut draft.terms);
    sweep_by(body, fates, &mut draft.terms, out)
}

fn sweep_by(body: Body<'_>, fates: Table<Fate>, terms: &mut Terms<'_>, out: &mut Writer) -> Contents
    requires names { IsScoped (length fates) (body_of body) }
    requires tame { IsTame 0 (body_of body) }
    requires below { Every (JoinBelow (length fates)) fates }
    ensures scoped { StaysScoped out.old out.new (length fates) }
    ensures tame { StaysTame out.old out.new 0 }
    ensures learns {
        Learns terms.old terms.new
          λ _. Wrote out.old out.new (Rewrites (sweeping (fate_in fates)) 0 (body_of body))
    }
    ensures items { KeepsItems terms.old terms.new }
    ensures typed {
        (count : ℕ) → IsTyped count (body_of body) → StaysTyped out.old out.new count
    }
{
    let mut sweeper = Sweeper {
        terms: terms.blank(),
        inventory: Inventory::new(fates.len()),
        fates,
    };
    swap(&mut sweeper.terms, terms);
    rewrite(body, TOP, &mut sweeper, out);
    swap(&mut sweeper.terms, terms);
    sweeper.inventory.contents()
}

#[derive(Drop)]
struct Sweeper<'a> {
    terms: Terms<'a>,
    fates: Table<Fate>,
    inventory: Inventory,
    ghost below: { Every (JoinBelow (length fates)) fates },
    ghost count: { length inventory.usages ≡ length fates },
}

impl<'a> Sweeper<'a> {
    #[inline]
    fn fate(&self, local: Local) -> Fate
        requires { local < length self.now.fates }
        ensures fate { result ≡ fate_in self.now.fates local }
        ensures below { JoinBelow (length self.now.fates) result }
    {
        self.fates.item(local)
    }

    /// The local to assign in place of this one.
    #[inline]
    fn receiver(&self, local: Local) -> Local
        requires { local < length self.now.fates }
        ensures receiver { result ≡ receiver (fate_in self.now.fates local) local }
        ensures below { result < length self.now.fates }
    {
        match self.fate(local) {
            Fate::Joined(copy) => copy,
            _ => local,
        }
    }

    #[inline]
    fn is_dropped(&self, target: Local, rvalue: &Rvalue<'_>) -> bool
        requires target { target < length self.now.fates }
        requires names { RvalueNames (below (length self.now.fates)) (rvalue_of rvalue.now) }
        ensures {
            let fate = fate_in self.now.fates in
            result ≡ is_dropped fate (fate target) (rvalue_of rvalue.now)
        }
    {
        match self.fate(target) {
            Fate::Dead => is_removable(rvalue),
            Fate::Live => self.copies_joined(rvalue),
            Fate::Joined(_) => false,
        }
    }

    #[inline]
    fn is_dropped_vector(&self, target: Local, operation: &VectorOp<'_>) -> bool
        requires { target < length self.now.fates }
        ensures {
            result ≡ is_dropped_vector (fate_in self.now.fates target) (vector_op_of operation.now)
        }
    {
        match self.fate(target) {
            Fate::Dead => is_removable_vector(operation),
            _ => false,
        }
    }

    /// The statement before this copy has assigned its target.
    #[inline]
    fn copies_joined(&self, rvalue: &Rvalue<'_>) -> bool
        requires { RvalueNames (below (length self.now.fates)) (rvalue_of rvalue.now) }
        ensures { result ≡ copies_joined (fate_in self.now.fates) (rvalue_of rvalue.now) }
    {
        match rvalue {
            Rvalue::Operand(Operand::Copy(source)) => matches!(self.fate(*source), Fate::Joined(_)),
            _ => false,
        }
    }
}

impl<'a> Rewriter for Sweeper<'a> {
    ghost rewriting = { sweeps λ (it : Self). (it.terms, it.fates) };

    ghost table = { λ (it : Self). it.terms };

    ghost scoping = { fixed_scope λ (it : Self). length it.fates };

    ghost typing = { keeps_terms λ _ (_ : Self). ⊤ };

    fn leaf(&mut self, leaf: Statement<'_>, _nesting: Nesting, out: &mut Writer) {
        self.inventory.leaf(&leaf);
        match leaf {
            Statement::Assign(target, rvalue) => {
                if !self.is_dropped(target, &rvalue) {
                    let receiver = self.receiver(target);
                    self.inventory.keep(receiver, &rvalue);
                    out.assign(receiver, rvalue);
                }
            }
            Statement::Call(target, name, operands) => {
                out.push(&Statement::Call(self.receiver(target), name, operands));
            }
            Statement::Vector(target, operation) => {
                if !self.is_dropped_vector(target, &operation) {
                    out.push(&Statement::Vector(self.receiver(target), operation));
                }
            }
            Statement::Label(_) => {}
            other => out.push(&other),
        }
    }

    fn test(&mut self, test: Operand) -> Operand {
        self.inventory.found.has_control = true;
        test
    }

    fn storage(&mut self, pointer: Local, ty: Ty, _out: &mut Writer) -> (Local, Ty) {
        self.inventory.storage(pointer);
        (pointer, ty)
    }

    fn refuse(&mut self) {
        self.terms.refuse();
    }
}
