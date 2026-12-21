// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Replaces calls of functions that aren't generic, such as instances, by their bodies.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Items use function_of };
ghost { from Rattle.mir.specs.Meaning use function_ref_of, operand_of };
ghost { from Rattle.mir.specs.Types.Items.ItemFunction use Function };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use
    AreTyped, HasItsTerms, HasTypes, IsTyped, IsTypedDraft, OperandIn, StaysTyped, keeps_terms,
    reads_in
};
ghost {
  from Rattle.mir_optimizer.specs.Copies use
    AddsTyped, AreDefined, Calls, CopiesCallee, Enters, Grows, IsEntered, KeepsHeader, callee_in,
    calling_scope, calls, inlining, inlining_scope, is_return, itself, own_terms, reads_own,
    renaming_scope, rewrites_by, sites, writes_closed
};
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Scoping use
    HasItsLocals, IsAllowed, IsScoped, StaysScoped, below, scoped_by
};
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Taming use
    AddsNoExit, IsPlain, IsTame, IsWalkable, StaysTame
};
ghost { from Rattle.mir_optimizer.specs.Terms use KeepsItems, count_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use Shows, Wrote };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Writing use Writes, after_writing, text as text_
};
ghost { from RattleLanguage.Proofs.Options use All };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Options use IfSome, MatchOption };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleMirOptimizer.Copying use Copies, in_block, passing };
ghost { from std.List use map };

use super::rename::Renaming;
use crate::draft::Draft;
use crate::mapping::{Mapping, map_leaf};
use crate::table::Table;
use crate::walk::{Nesting, Rewriter, TOP, rewrite, rewrite_statement};
use crate::writer::Writer;
use base::ItemId;
use mir::{
    Body, BodyBuf, Function, FunctionRef, List, Local, Operand, PackedFunction, Statement, Ty,
};
use std::mem::replace;

/// The heuristic's part. Nothing is assumed of it.
pub trait Advice {
    fn inlines(&mut self) -> bool;
}

/// The functions that may be inlined. They have been optimized, so none is a coroutine.
pub trait Callees {
    ghost offers: { Self → ℕ → Function → Type 0 } = { λ _ _ _. ⊤ };

    fn get(&self, id: ItemId) -> Option<&PackedFunction>
        ensures offered { IfSome result λ it. offers self.now id it.now }
        ensures walkable { IfSome result λ it. IsWalkable it.now };
}

pub fn inline<A: Advice, C: Callees>(
    body: Body<'_>,
    advice: &mut A,
    callees: &C,
    draft: &mut Draft<'_>,
    out: &mut Writer,
)
    requires names { IsScoped (length draft.old.locals) (body_of body) }
    requires tame { IsTame 0 (body_of body) }
    requires typed { IsTypedDraft draft.old (body_of body) }
    ensures header { KeepsHeader draft.old draft.new }
    ensures body {
        Grows draft.old draft.new λ host.
          AreDefined host.program (C-Callees.offers callees.now)
          → Wrote out.old out.new
              (Copies host (itself host draft.old.locals λ _. false) 0 (body_of body))
    }
    ensures items { KeepsItems draft.old.terms draft.new.terms }
    ensures grows { length draft.old.locals ≤ length draft.new.locals }
    ensures scoped { StaysScoped out.old out.new (length draft.new.locals) }
    ensures tame { StaysTame out.old out.new 0 }
    ensures types { HasTypes draft.new }
    ensures typed { StaysTyped out.old out.new (count_of draft.new.terms) }
{
    hooks::inlining();
    let own_locals = draft.locals.len();
    let copier = Copier {
        renaming: Renaming::take(&mut draft.terms),
        target: 0,
        has_exits: false,
    };
    let mut inliner = Inliner {
        copier,
        locals: replace(&mut draft.locals, Table::new()),
        own_locals,
        callees,
        advice,
    };
    rewrite(body, TOP, &mut inliner, out);
    inliner.give_back(draft);
}

struct Inliner<'a, 'h, A, C> {
    copier: Copier<'a>,
    locals: Table<Ty>,
    own_locals: u32,
    callees: &'h C,
    advice: &'h mut A,
    ghost has_own: { own_locals ≤ length locals },
    ghost has_types: { AreTyped (count_of copier.renaming.terms) locals },
}

/// A derive would bound every parameter.
impl<'a, 'h, A, C> Drop for Inliner<'a, 'h, A, C> {
    fn drop(&mut self);
}

impl<'a, 'h, A, C> Inliner<'a, 'h, A, C> {
    fn give_back(&mut self, draft: &mut Draft<'a>)
        ensures given {
            (draft.new.terms ≡ self.old.copier.renaming.terms)
            × (draft.new.locals ≡ self.old.locals)
        }
        ensures header { KeepsHeader draft.old draft.new }
    {
        self.copier.renaming.give_back(&mut draft.terms);
        self.own_locals = 0;
        draft.locals = replace(&mut self.locals, Table::new());
    }
}

impl<'a, 'h, A: Advice, C: Callees> Rewriter for Inliner<'a, 'h, A, C> {
    ghost rewriting = {
        inlining C-Callees.offers
          λ (it : Self). ((it.copier.renaming.terms, it.locals), it.own_locals, it.callees.now)
    };

    ghost table = { λ (it : Self). it.copier.renaming.terms };

    ghost scoping = { scoped_by (λ (it : Self). (it.own_locals, it.locals)) inlining_scope };

    ghost typing = { keeps_terms (reads_in λ (it : Self). it.copier.renaming.terms) };

    fn leaf(&mut self, leaf: Statement<'_>, nesting: Nesting, out: &mut Writer) {
        let Statement::Call(target, name, arguments) = &leaf else {
            return out.push(&leaf);
        };
        let Some(id) = plain_function(name) else {
            return out.push(&leaf);
        };
        if !self.advice.inlines() {
            return out.push(&leaf);
        }

        let callees = self.callees;
        let Some(packed) = callees.get(id) else {
            return out.push(&leaf);
        };
        let callee = packed.get();
        if !self.copier.enter(id, &callee, &mut self.locals) {
            return out.push(&leaf);
        }
        self.copier
            .write(*target, arguments.clone(), callee.body.clone(), out);
    }

    fn test(&mut self, test: Operand) -> Operand {
        test
    }

    fn storage(&mut self, pointer: Local, ty: Ty, _out: &mut Writer) -> (Local, Ty) {
        (pointer, ty)
    }

    fn refuse(&mut self) {
        self.copier.renaming.refuse();
    }
}

fn plain_function(name: &FunctionRef<'_>) -> Option<ItemId>
    ensures { IfSome result λ id. function_ref_of name.now ≡ Syntax.function id [] }
{
    let FunctionRef::Function(id, generics) = name else {
        return None;
    };
    if generics.len() == 0 { Some(*id) } else { None }
}

/// Copies a callee into a block, which each `Return` leaves.
#[derive(Drop)]
struct Copier<'a> {
    renaming: Renaming<'a>,
    target: Local,
    has_exits: bool,
}

impl<'a> Copier<'a> {
    /// Says whether the callee can be copied.
    fn enter(&mut self, id: ItemId, callee: &Function<'_>, locals: &mut Table<Ty>) -> bool
        requires locals { HasItsLocals callee.now }
        requires terms { HasItsTerms callee.now }
        requires plain { IsPlain callee.now }
        ensures body { (function_of callee.now).body ≡ body_of callee.now.body }
        ensures grows { length locals.old ≤ length locals.new }
        ensures rest { self.new ≡ record self.old { renaming = self.new.renaming } }
        ensures placed {
            IsTrue result
            → renaming_scope.IsSound self.new.renaming
              × renaming_scope.Suffices (length locals.new) self.new.renaming
              × IsScoped self.new.renaming.local_count (body_of callee.now.body)
        }
        ensures enters {
            Enters self.old.renaming self.new.renaming locals.old locals.new λ host terms.
              IsTrue result
              → (self.new.renaming.first_local ≡ length locals.old)
                × IsEntered host (function_of callee.now) [] terms self.new.renaming.first_local
        }
        ensures items { KeepsItems self.old.renaming.terms self.new.renaming.terms }
        ensures terms {
            IsTrue result → IsTyped (own_terms self.new.renaming) (body_of callee.now.body)
        }
        ensures typed { AddsTyped self.old.renaming self.new.renaming locals.old locals.new }
    {
        let instance = self.renaming.function(id);
        self.renaming.enter(callee, instance, locals)
    }

    /// Refuses a call with more arguments than the callee has locals.
    fn write(
        &mut self,
        target: Local,
        arguments: List<'_, Operand>,
        body: Body<'_>,
        out: &mut Writer,
    )
        requires sound { renaming_scope.IsSound self.old.renaming }
        requires names { IsScoped self.old.renaming.local_count (body_of body) }
        requires tame { IsTame 0 (body_of body) }
        requires typed { IsTyped (own_terms self.old.renaming) (body_of body) }
        ensures learns {
            Shows sites self.old.renaming self.new.renaming λ site.
              (has_block : Bool) × (copy : Syntax.Body) × Writes out.old out.new
                (passing site.first (map operand_of arguments) (in_block has_block copy))
              × CopiesCallee
                  (record { site = site; target = target; has_block = has_block })
                  (body_of body)
                  copy
        }
        ensures items { KeepsItems self.old.renaming.terms self.new.renaming.terms }
        ensures room {
            (count : ℕ)
            → calling_scope.Suffices count (self.old.renaming, target)
            → All (IsAllowed (below count)) (map operand_of arguments)
            → StaysScoped out.old out.new count
        }
        ensures tame { AddsNoExit out.old out.new }
        ensures typed {
            (count : ℕ)
            → count_of self.new.renaming.terms ≤ count
            → All (OperandIn count) (map operand_of arguments)
            → StaysTyped out.old out.new count
        }
    {
        if arguments.len() > self.renaming.local_count as usize {
            return self.renaming.refuse();
        }
        pass(self.renaming.first_local, arguments, out);
        self.target = target;
        self.has_exits = false;

        let outer = out.open();
        self.copy(body, out);
        close(self.has_exits, outer, out);
    }

    fn copy(&mut self, mut body: Body<'_>, out: &mut Writer)
        requires sound { renaming_scope.IsSound self.old.renaming }
        requires names { IsScoped self.old.renaming.local_count (body_of body) }
        requires tame { IsTame 0 (body_of body) }
        requires typed { IsTyped (own_terms self.old.renaming) (body_of body) }
        ensures learns {
            Calls
              (self.old.renaming, self.old.target, self.old.has_exits)
              (self.new.renaming, self.new.target, self.new.has_exits)
              λ w. Wrote out.old out.new (CopiesCallee w (body_of body))
        }
        ensures items { KeepsItems self.old.renaming.terms self.new.renaming.terms }
        ensures room {
            (count : ℕ)
            → calling_scope.Suffices count (self.old.renaming, self.old.target)
            → StaysScoped out.old out.new count
        }
        ensures tame {
            (more : ℕ) → (IsTrue self.new.has_exits → 1 ≤ more) → StaysTame out.old out.new more
        }
        ensures typed {
            (count : ℕ)
            → count_of self.new.renaming.terms ≤ count
            → StaysTyped out.old out.new count
        }
    {
        while let Some(statement) = body.next() {
            if let Some(value) = returned(&statement) {
                let renamed = self.renaming.operand(value);
                return out.copy(self.target, renamed);
            }
            rewrite_statement(statement, TOP, self, out);
        }
        out.push(&Statement::Unreachable);
    }
}

impl<'a> Rewriter for Copier<'a> {
    ghost rewriting = {
        rewrites_by
          (calls λ (it : Self). (it.renaming, it.target, it.has_exits))
          (λ w. w.site.host)
          callee_in
          λ _. ⊤
    };

    ghost table = { λ (it : Self). it.renaming.terms };

    ghost scoping = { scoped_by (λ (it : Self). (it.renaming, it.target)) calling_scope };

    ghost exits = { λ more (it : Self). IsTrue it.has_exits → 1 ≤ more };

    ghost reading = { reads_own λ (it : Self). it.renaming };

    ghost typing = { writes_closed λ (it : Self). it.renaming };

    fn leaf(&mut self, leaf: Statement<'_>, nesting: Nesting, out: &mut Writer) {
        let Some(value) = returned(&leaf) else {
            return map_leaf(leaf, &mut self.renaming, out);
        };
        let renamed = self.renaming.operand(value);
        out.copy(self.target, renamed);
        out.push(&Statement::Exit(nesting.targets));
        self.has_exits = true;
    }

    fn test(&mut self, test: Operand) -> Operand {
        self.renaming.operand(test)
    }

    fn storage(&mut self, pointer: Local, ty: Ty, _out: &mut Writer) -> (Local, Ty) {
        (self.renaming.local(pointer), self.renaming.ty(ty))
    }

    fn refuse(&mut self) {
        self.renaming.refuse();
    }
}

#[inline]
fn returned(statement: &Statement<'_>) -> Option<Operand>
    ensures {
        MatchOption result
          (is_return (statement_of statement.now) ≡ false)
          λ value. statement_of statement.now ≡ Syntax.return (operand_of value)
    }
{
    match statement {
        Statement::Return(value) => Some(*value),
        _ => None,
    }
}

fn pass(first: Local, mut arguments: List<'_, Operand>, out: &mut Writer)
    requires { first + length arguments < 2 ^ 32 }
    ensures { Writes out.old out.new (passing first (map operand_of arguments) Syntax.skip) }
{
    let mut parameter = first;
    while let Some(argument) = arguments.next() {
        out.copy(parameter, argument);
        parameter += 1;
    }
}

/// A body that returns only at its end needs no block, which would hide its result from `propagate`.
fn close(has_block: bool, outer: BodyBuf, out: &mut Writer)
    ensures { text_ out.new ≡ after_writing (in_block has_block (text_ out.old)) (body_of outer) }
{
    if has_block {
        return out.close_block(outer);
    }
    let statements = out.close(outer);
    out.append(statements);
}
