// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Puts each value of a local that is assigned many times in a local of its own first.
//!
//! That undoes lowering's reuse of temporaries, so that facts about those values last.

ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Meaning use rvalue_of };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use
    AreTyped, HasTypes, IsTyped, IsTypedDraft, RvalueIn, StaysTyped
};
ghost { from Rattle.mir_optimizer.specs.Propagating.Propagation use Propagates };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Scoping use
    Bounded, IsScoped, IsSteady, RvalueNames, StaysScoped, below
};
ghost {
  from Rattle.mir_optimizer.specs.Propagating.Separating use
    AddsCopies, AddsLocals, AddsNoTerm, Outcome, Separated, bounding, old_scope, same_terms,
    separating, separating_scope
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Taming use AddsNoExit, IsTame, StaysTame };
ghost {
  from Rattle.mir_optimizer.specs.Terms use AreLaidOut, IsTypeBelow, KeepsItems, Learns, count_of
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use Shows, Wrote };
ghost { from RattleDenotation.Context use Context };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::draft::Draft;
use crate::mapping::{Mapping, map_leaf, map_rvalue};
use crate::table::Table;
use crate::terms::Terms;
use crate::uses::target_of;
use crate::walk::{Nesting, Rewriter, TOP, Visitor, rewrite, visit};
use crate::writer::Writer;
use limits::MAX_SEPARATED_BYTES;
use mir::{Body, Local, Operand, Rvalue, Statement, TermIndex, Ty};
use std::marker::Model;
use std::mem::{replace, swap};

pub fn separate(body: Body<'_>, draft: &mut Draft<'_>, out: &mut Writer)
    requires parameters { draft.old.parameter_count ≤ length draft.old.locals }
    requires names { IsScoped (length draft.old.locals) (body_of body) }
    requires tame { IsTame 0 (body_of body) }
    requires typed { IsTypedDraft draft.old (body_of body) }
    ensures rest {
        draft.new ≡ record draft.old { terms = draft.new.terms; locals = draft.new.locals }
    }
    ensures body {
        Learns draft.old.terms draft.new.terms λ c. Wrote out.old out.new λ new.
          (AreLaidOut c draft.old.locals → AddsLocals c draft.old.locals draft.new.locals)
          × Propagates c draft.old.locals draft.new.locals (body_of body) new
    }
    ensures items { KeepsItems draft.old.terms draft.new.terms }
    ensures grows { length draft.old.locals ≤ length draft.new.locals }
    ensures scoped { StaysScoped out.old out.new (length draft.new.locals) }
    ensures tame { StaysTame out.old out.new 0 }
    ensures types { HasTypes draft.new }
    ensures typed { StaysTyped out.old out.new (count_of draft.new.terms) }
{
    let large = large_locals(&mut draft.terms, &draft.locals);
    let is_done = separate_body(body, draft.parameter_count, &large, &mut draft.locals, out);
    draft.terms.require(is_done);
}

/// A copy of one of these would take as much room again in the frame.
fn large_locals(terms: &mut Terms<'_>, locals: &Table<Ty>) -> Vec<Local>
    requires { AreTyped (count_of terms.old) locals.now }
    ensures locals { All (λ local. local < length locals.now) result }
    ensures learns { Learns terms.old terms.new λ _. ⊤ }
    ensures items { KeepsItems terms.old terms.new }
{
    let mut large = Vec::new();
    for local in 0..locals.len() {
        if is_large(terms, locals.item(local)) {
            large.push(local);
        }
    }
    large
}

fn is_large(terms: &mut Terms<'_>, ty: Ty) -> bool
    requires { IsTypeBelow (count_of terms.old) ty }
    ensures learns { Learns terms.old terms.new λ _. ⊤ }
    ensures items { KeepsItems terms.old terms.new }
{
    let Ty::Term(_) = ty else {
        return false;
    };
    match terms.size(ty) {
        Some(size) => size.bytes > MAX_SEPARATED_BYTES,
        None => false,
    }
}

/// Gives `false` if it has refused.
fn separate_body(
    body: Body<'_>,
    parameter_count: u32,
    large: &[Local],
    locals: &mut Table<Ty>,
    out: &mut Writer,
) -> bool
    requires parameters { parameter_count ≤ length locals.old }
    requires names { IsScoped (length locals.old) (body_of body) }
    requires large { All (λ local. local < length locals.old) large.now }
    requires tame { IsTame 0 (body_of body) }
    ensures grows { length locals.old ≤ length locals.new }
    ensures scoped { StaysScoped out.old out.new (length locals.new) }
    ensures tame { StaysTame out.old out.new 0 }
    ensures types { (count : ℕ) → AreTyped count locals.old → AreTyped count locals.new }
    ensures typed {
        (count : ℕ) → IsTyped count (body_of body) → StaysTyped out.old out.new count
    }
    ensures learns {
        IsTrue result
        → AddsCopies locals.old locals.new
          × Wrote out.old out.new
              λ new. (c : Context) → Propagates c locals.old locals.new (body_of body) new
    }
{
    let count = locals.len();
    let mut assignments = count_assignments(body.clone(), count);
    count_arguments(parameter_count, &mut assignments);
    for &local in large {
        assignments.put(local, 0);
    }
    let mut separator = Separator::new(assignments, replace(locals, Table::new()));
    rewrite(body, TOP, &mut separator, out);
    separator.finish(locals)
}

fn count_assignments(body: Body<'_>, local_count: u32) -> Table<u8>
    requires { IsScoped local_count (body_of body) }
    ensures { local_count ≤ length result }
{
    let mut counts = Counts {
        assignments: Table::filled(local_count, 0u8),
    };
    visit(body, &mut counts);
    replace(&mut counts.assignments, Table::new())
}

/// A parameter's argument is its first value.
fn count_arguments(parameter_count: u32, assignments: &mut Table<u8>)
    requires { parameter_count ≤ length assignments.old }
    ensures { length assignments.new ≡ length assignments.old }
{
    for parameter in 0..parameter_count {
        let count = assignments.item(parameter).saturating_add(1);
        assignments.put(parameter, count);
    }
}

#[derive(Drop)]
struct Counts {
    assignments: Table<u8>,
}

impl Visitor for Counts {
    ghost needs = { record { IsSound = λ _. ⊤; Allows = λ it. below (length it.assignments) } };

    fn statement(&mut self, statement: &Statement<'_>) {
        if let Some(local) = target_of(statement) {
            let count = self.assignments.item(local).saturating_add(1);
            self.assignments.put(local, count);
        }
    }
}

/// Keeps the locals that the function had.
#[derive(Clone, Copy)]
pub struct OldLocals {
    count: u32,
    has_refused: bool,
}

impl OldLocals {
    pub fn new(count: u32) -> Self
        ensures { (result.count ≡ count) × (result.has_refused ≡ false) }
    {
        OldLocals {
            count,
            has_refused: false,
        }
    }

    pub fn accepts(self) -> bool
        ensures { IsTrue result → self.has_refused ≡ false }
    {
        !self.has_refused
    }
}

impl Mapping for OldLocals {
    ghost maps = { bounding };

    ghost scoping = { old_scope };

    ghost typing = { same_terms _ };

    #[inline]
    fn operand(&mut self, operand: Operand) -> Operand {
        operand
    }

    #[inline]
    fn local(&mut self, local: Local) -> Local {
        local
    }

    #[inline]
    fn ty(&mut self, ty: Ty) -> Ty {
        ty
    }

    #[inline]
    fn term(&mut self, index: TermIndex) -> TermIndex {
        index
    }
}

#[derive(Drop)]
pub struct Separator {
    original: OldLocals,
    assignments: Table<u8>,
    locals: Table<Ty>,
    ghost invariant: {
        (original.count ≤ length locals) × (original.count ≤ length assignments)
    },
}

impl Model for Separator {
    ghost Value = { Outcome };

    ghost Separator = {
        λ original assignments locals. (original, locals)
    };
}

impl Separator {
    fn new(assignments: Table<u8>, locals: Table<Ty>) -> Self
        requires { length locals ≤ length assignments }
        ensures { (result.0.count ≡ length locals) × (result.1 ≡ locals) }
    {
        Separator {
            original: OldLocals {
                count: locals.len(),
                has_refused: false,
            },
            assignments,
            locals,
        }
    }

    /// Gives `false` if it has refused.
    fn finish(&mut self, locals: &mut Table<Ty>) -> bool
        ensures tables {
            (locals.new ≡ self.old.1) × (IsTrue result → self.old.0.has_refused ≡ false)
        }
        ensures count { self.old.0.count ≤ length self.old.1 }
    {
        self.original.count = 0;
        swap(&mut self.locals, locals);
        !self.original.has_refused
    }

    fn assign(&mut self, target: Local, rvalue: Rvalue<'_>, out: &mut Writer)
        requires sound { AddsNoTerm self.old }
        requires target { target < self.old.0.count }
        requires names { RvalueNames (below self.old.0.count) (rvalue_of rvalue) }
        ensures steady { IsSteady separating_scope self.old self.new }
        ensures room { Bounded separating_scope self.old self.new (StaysScoped out.old out.new) }
        ensures tame { AddsNoExit out.old out.new }
        ensures typed {
            (count : ℕ) → RvalueIn count (rvalue_of rvalue) → StaysTyped out.old out.new count
        }
        ensures learns {
            Shows separating.worlds self.old self.new λ w.
              Wrote out.old out.new (Separated w (Syntax.assign target (rvalue_of rvalue)))
        }
    {
        if !is_worth_a_local(self.assignments.item(target), &rvalue) {
            map_rvalue(target, rvalue, &mut self.original, out);
            return;
        }

        let ty = self.locals.item(target);
        let fresh = self.locals.push(ty);
        map_rvalue(fresh, rvalue, &mut self.original, out);
        out.copy(target, Operand::Copy(fresh));
    }
}

impl Rewriter for Separator {
    ghost rewriting = { separating };

    ghost scoping = { separating_scope };

    ghost typing = { same_terms _ };

    fn leaf(&mut self, leaf: Statement<'_>, _nesting: Nesting, out: &mut Writer) {
        let Statement::Assign(target, rvalue) = leaf else {
            return map_leaf(leaf, &mut self.original, out);
        };
        self.assign(target, rvalue, out);
    }

    fn test(&mut self, test: Operand) -> Operand {
        self.original.operand(test)
    }

    fn storage(&mut self, pointer: Local, ty: Ty, _out: &mut Writer) -> (Local, Ty) {
        (pointer, ty)
    }

    fn refuse(&mut self) {
        self.original.has_refused = true;
    }
}

fn is_worth_a_local(assignments: u8, rvalue: &Rvalue<'_>) -> bool {
    assignments > 1 && !matches!(rvalue, Rvalue::Operand(_))
}
