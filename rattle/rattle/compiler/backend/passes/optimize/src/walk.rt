// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Traverses bodies. A *leaf* is a statement that holds no body.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Meaning use operand_of, ty_of };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use
    Given, IsTyped, OperandIn, Reading, Retypes, StatementIn, StaysTyped, StillReads, TypeIn,
    Typing, WholeIn, reads_none, untyped
};
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Scoping use
    Bounded, IsAllowed, IsSteady, NamesOnly, Needs, Scoping, StaysScoped, StillMeets, Takes,
    TakesWhole, allowed, below, no_needs, unscoped
};
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Taming use
    AddsNoExit, Enclosed, Exits, IsTame, IsTameStatement, StaysTame, no_exits
};
ghost { from Rattle.mir_optimizer.specs.Terms use KeepsItems, Known, no_terms };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Walking use
    Carries, Everywhere, HoldsBodies, IsBranch, IsBranchOf, IsLeaf, Keeps, Rewrites,
    RewritesStatement, Rewriting, Shows, Visits, Wrote, carries_nothing, first_arm, no_worlds,
    other_arms
};
ghost { from RattleLanguage.Options use is_some };
ghost { from RattleLemmas.Tests use MatchBool };

mod rewriting;
mod tasks;

use crate::writer::Writer;
use mir::{Arm, Body, List, Local, Operand, Preorder, Statement, Ty};
use rewriting::Rewrite;
use stack::run;
use tasks::Task;

/// A `Cond` or a `Switch`. A `Cond`'s first arm has the key 1.
#[derive(Drop)]
pub struct Branch<'b> {
    test: Operand,
    on_true: Option<Body<'b>>,
    keyed: List<'b, Arm<'b>>,
    otherwise: Option<Body<'b>>,
}

const TRUE: [u128; 1] = [1];

impl<'b> Branch<'b> {
    pub fn of(statement: &Statement<'b>) -> Self
        requires { IsBranch (statement_of statement.now) }
        ensures { IsBranchOf (statement_of statement.now) result }
    {
        match statement {
            Statement::Cond(test, on_true, on_false) => Branch {
                test: *test,
                on_true: Some(on_true.clone()),
                keyed: List::empty(),
                otherwise: Some(on_false.clone()),
            },
            Statement::Switch(test, arms, otherwise) => Branch {
                test: *test,
                on_true: None,
                keyed: arms.clone(),
                otherwise: Some(otherwise.clone()),
            },
            _ => unreachable!(),
        }
    }

    pub fn copy(&self) -> Self
        ensures { result ≡ self.now }
    {
        Branch {
            test: self.test,
            on_true: copy_of(&self.on_true),
            keyed: self.keyed(),
            otherwise: copy_of(&self.otherwise),
        }
    }

    pub fn test(&self) -> Operand
        ensures { result ≡ self.now.test }
    {
        self.test
    }

    pub fn is_cond(&self) -> bool
        ensures { result ≡ is_some self.now.on_true }
    {
        self.on_true.is_some()
    }

    pub fn keyed(&self) -> List<'b, Arm<'b>>
        ensures { result ≡ self.now.keyed }
    {
        self.keyed.clone()
    }

    /// How many arms are left.
    pub fn len(&self) -> usize {
        let others = self.on_true.is_some() as usize + self.otherwise.is_some() as usize;
        self.keyed.len().saturating_add(others)
    }

    /// The last arm has no keys.
    pub fn next_arm(&mut self) -> Option<Arm<'b>>
        ensures first { result ≡ first_arm self.old }
        ensures others { self.new ≡ other_arms self.old }
    {
        if let Some(body) = self.on_true.take() {
            return Some(Arm {
                keys: List::new(&TRUE),
                body,
            });
        }
        if let Some(arm) = self.keyed.next() {
            return Some(arm);
        }
        Some(Arm {
            keys: List::empty(),
            body: self.otherwise.take()?,
        })
    }
}

/// Whether a leaf never goes on to the next statement.
#[inline]
pub fn is_jump(statement: &Statement<'_>) -> bool {
    matches!(
        statement,
        Statement::Exit(_) | Statement::Return(_) | Statement::Abort(_) | Statement::Unreachable
    )
}

/// What lies around a statement.
#[derive(Clone, Copy)]
pub struct Nesting {
    /// The blocks and loops.
    pub targets: u32,
}

pub const TOP: Nesting = Nesting { targets: 0 };

impl Nesting {
    pub fn in_target(self) -> Nesting
        requires { self.targets < 2 ^ 32 - 1 }
        ensures { result.targets ≡ suc self.targets }
    {
        Nesting {
            targets: self.targets + 1,
        }
    }
}

pub trait Visitor {
    ghost visits: { Visits Self } = { record { worlds = no_worlds Self; Seen = λ _ _. ⊤ } };

    ghost needs: { Needs Self } = { no_needs Self };

    ghost carries: { Carries Self } = { carries_nothing Self };

    ghost reading: { Reading Self } = { reads_none Self };

    /// Sees each statement, before those inside it.
    fn statement(&mut self, statement: &Statement<'_>)
        requires sound { needs.IsSound self.old }
        requires names { NamesOnly (needs.Allows self.old) (statement_of statement.now) }
        requires typed {
            Given reading self.old λ count. StatementIn count (statement_of statement.now)
        }
        ensures shows {
            Shows visits.worlds self.old self.new λ w. visits.Seen w (statement_of statement.now)
        }
        ensures keeps {
            Keeps carries.worlds self.old self.new λ w. carries.Given w (statement_of statement.now)
        }
        ensures meets { StillMeets needs self.old self.new }
        ensures reads { StillReads reading self.old self.new };
}

pub fn visit<V: Visitor>(body: Body<'_>, visitor: &mut V)
    requires sound { V-Visitor.needs.IsSound visitor.old }
    requires names { Everywhere (NamesOnly (V-Visitor.needs.Allows visitor.old)) (body_of body) }
    requires typed { Given V-Visitor.reading visitor.old λ count. IsTyped count (body_of body) }
    ensures shows {
        Shows V-Visitor.visits.worlds visitor.old visitor.new
          λ w. Everywhere (V-Visitor.visits.Seen w) (body_of body)
    }
    ensures keeps {
        Keeps V-Visitor.carries.worlds visitor.old visitor.new
          λ w. Everywhere (V-Visitor.carries.Given w) (body_of body)
    }
    ensures meets { StillMeets V-Visitor.needs visitor.old visitor.new }
    ensures reads { StillReads V-Visitor.reading visitor.old visitor.new }
{
    let mut walk = Preorder::new(body, ());
    while let Some(statement) = &walk.next_untagged() {
        visitor.statement(statement);
        walk.enter(statement, ());
    }
}

/// A rewrite that keeps a body's control flow.
pub trait Rewriter {
    ghost rewriting: { Rewriting Self } = {
        record { worlds = no_worlds Self; rules = λ w. absurd w }
    };

    ghost table: { Self → Known } = { λ _. no_terms };

    ghost scoping: { Scoping Self } = { unscoped Self };

    ghost exits: { Exits Self } = { no_exits Self };

    ghost reading: { Reading Self } = { reads_none Self };

    ghost typing: { Typing Self } = { untyped Self };

    /// Writes what takes a leaf's place.
    fn leaf(&mut self, leaf: Statement<'_>, nesting: Nesting, out: &mut Writer)
        requires sound { scoping.IsSound self.old }
        requires names { Takes scoping self.old (statement_of leaf) }
        requires leaf { IsLeaf nesting.targets (statement_of leaf) }
        requires typed { Given reading self.old λ count. StatementIn count (statement_of leaf) }
        ensures learns {
            Shows rewriting.worlds self.old self.new λ w.
              Wrote out.old out.new
                ((rewriting.rules w).Leaf nesting.targets (statement_of leaf))
        }
        ensures items { KeepsItems (table self.old) (table self.new) }
        ensures steady { IsSteady scoping self.old self.new }
        ensures room { Bounded scoping self.old self.new (StaysScoped out.old out.new) }
        ensures tame {
            Enclosed exits self.old self.new
              λ more. StaysTame out.old out.new (nesting.targets + more)
        }
        ensures reads { StillReads reading self.old self.new }
        ensures typed {
            Retypes typing self.old self.new
              λ from to. StatementIn from (statement_of leaf) → StaysTyped out.old out.new to
        };

    fn test(&mut self, test: Operand) -> Operand
        requires sound { scoping.IsSound self.old }
        requires names { IsAllowed (allowed scoping self.old) (operand_of test) }
        requires typed { Given reading self.old λ count. OperandIn count (operand_of test) }
        ensures learns {
            Shows rewriting.worlds self.old self.new
              λ w. (rewriting.rules w).Test (operand_of test) (operand_of result)
        }
        ensures items { KeepsItems (table self.old) (table self.new) }
        ensures steady { IsSteady scoping self.old self.new }
        ensures room {
            Bounded scoping self.old self.new λ count. IsAllowed (below count) (operand_of result)
        }
        ensures tame { Enclosed exits self.old self.new λ _. ⊤ }
        ensures reads { StillReads reading self.old self.new }
        ensures typed {
            Retypes typing self.old self.new
              λ from to. OperandIn from (operand_of test) → OperandIn to (operand_of result)
        };

    /// What this writes starts the storage's body.
    fn storage(&mut self, pointer: Local, ty: Ty, out: &mut Writer) -> (Local, Ty)
        requires sound { scoping.IsSound self.old }
        requires names { allowed scoping self.old pointer }
        requires typed { Given reading self.old λ count. TypeIn count (ty_of ty) }
        ensures learns {
            Shows rewriting.worlds self.old self.new λ w.
              Wrote out.old out.new
                λ before. (rewriting.rules w).Storage pointer (ty_of ty) before result
        }
        ensures items { KeepsItems (table self.old) (table self.new) }
        ensures steady { IsSteady scoping self.old self.new }
        ensures room {
            Bounded scoping self.old self.new
              λ count. (result.0 < count) × StaysScoped out.old out.new count
        }
        ensures tame { Enclosed exits self.old self.new λ _. AddsNoExit out.old out.new }
        ensures reads { StillReads reading self.old self.new }
        ensures typed {
            Retypes typing self.old self.new λ from to.
              TypeIn from (ty_of ty) → TypeIn to (ty_of result.1) × StaysTyped out.old out.new to
        };

    /// Gives up on the function, which then stays as it is.
    fn refuse(&mut self)
        requires sound { scoping.IsSound self.old }
        ensures learns { Shows rewriting.worlds self.old self.new λ _. ⊥ }
        ensures items { KeepsItems (table self.old) (table self.new) }
        ensures steady { IsSteady scoping self.old self.new }
        ensures room { Bounded scoping self.old self.new λ _. ⊤ }
        ensures tame { Enclosed exits self.old self.new λ _. ⊤ }
        ensures reads { StillReads reading self.old self.new }
        ensures typed { Retypes typing self.old self.new λ _ _. ⊤ };
}

pub fn rewrite<R: Rewriter>(body: Body<'_>, nesting: Nesting, rewriter: &mut R, out: &mut Writer)
    requires sound { R-Rewriter.scoping.IsSound rewriter.old }
    requires names { Everywhere (Takes R-Rewriter.scoping rewriter.old) (body_of body) }
    requires tame { IsTame nesting.targets (body_of body) }
    requires typed { Given R-Rewriter.reading rewriter.old λ count. IsTyped count (body_of body) }
    ensures learns {
        Shows R-Rewriter.rewriting.worlds rewriter.old rewriter.new λ w.
          Wrote out.old out.new
            (Rewrites (R-Rewriter.rewriting.rules w) nesting.targets (body_of body))
    }
    ensures items { KeepsItems (R-Rewriter.table rewriter.old) (R-Rewriter.table rewriter.new) }
    ensures steady { IsSteady R-Rewriter.scoping rewriter.old rewriter.new }
    ensures room { Bounded R-Rewriter.scoping rewriter.old rewriter.new (StaysScoped out.old out.new) }
    ensures tame {
        Enclosed R-Rewriter.exits rewriter.old rewriter.new
          λ more. StaysTame out.old out.new (nesting.targets + more)
    }
    ensures reads { StillReads R-Rewriter.reading rewriter.old rewriter.new }
    ensures typed {
        Retypes R-Rewriter.typing rewriter.old rewriter.new
          λ from to. IsTyped from (body_of body) → StaysTyped out.old out.new to
    }
{
    run(&mut Rewrite { rewriter, out }, Task::Body(body, nesting));
}

#[inline]
pub fn rewrite_statement<R: Rewriter>(
    statement: Statement<'_>,
    nesting: Nesting,
    rewriter: &mut R,
    out: &mut Writer,
)
    requires sound { R-Rewriter.scoping.IsSound rewriter.old }
    requires names { TakesWhole R-Rewriter.scoping rewriter.old (statement_of statement) }
    requires tame { IsTameStatement nesting.targets (statement_of statement) }
    requires typed { Given R-Rewriter.reading rewriter.old λ count. WholeIn count (statement_of statement) }
    ensures learns {
        Shows R-Rewriter.rewriting.worlds rewriter.old rewriter.new λ w.
          Wrote out.old out.new
            (RewritesStatement (R-Rewriter.rewriting.rules w) nesting.targets (statement_of statement))
    }
    ensures items { KeepsItems (R-Rewriter.table rewriter.old) (R-Rewriter.table rewriter.new) }
    ensures steady { IsSteady R-Rewriter.scoping rewriter.old rewriter.new }
    ensures room { Bounded R-Rewriter.scoping rewriter.old rewriter.new (StaysScoped out.old out.new) }
    ensures tame {
        Enclosed R-Rewriter.exits rewriter.old rewriter.new
          λ more. StaysTame out.old out.new (nesting.targets + more)
    }
    ensures reads { StillReads R-Rewriter.reading rewriter.old rewriter.new }
    ensures typed {
        Retypes R-Rewriter.typing rewriter.old rewriter.new
          λ from to. WholeIn from (statement_of statement) → StaysTyped out.old out.new to
    }
{
    if holds_bodies(&statement) {
        run(
            &mut Rewrite { rewriter, out },
            Task::Inside(&statement, nesting),
        );
    } else {
        rewriter.leaf(statement, nesting, out);
    }
}

#[inline]
pub fn holds_bodies(statement: &Statement<'_>) -> bool
    ensures only { HoldsBodies (statement_of statement.now) → result ≡ true }
    ensures kind {
        MatchBool result (HoldsBodies (statement_of statement.now)) (
          (depth : ℕ)
          → IsTameStatement depth (statement_of statement.now)
          → IsLeaf depth (statement_of statement.now))
    }
{
    match statement {
        Statement::Block(_)
        | Statement::Loop(_)
        | Statement::WithStorage(..)
        | Statement::Cond(..)
        | Statement::Switch(..) => true,
        _ => false,
    }
}

fn copy_of<'b>(body: &Option<Body<'b>>) -> Option<Body<'b>>
    ensures { result ≡ body.now }
{
    match body {
        Some(it) => Some(it.clone()),
        None => None,
    }
}
