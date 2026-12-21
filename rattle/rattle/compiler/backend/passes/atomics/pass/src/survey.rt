// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a body has.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Meaning use intrinsic_of };
ghost { from Rattle.mir.types use body-Statement as Statement_variants_ };
ghost { from Rattle.one_thread.specs.Pass use is_alone };
ghost { from Rattle.plain_atomics.specs.Rewriting use AddsIntegers };
ghost {
  from Rattle.plain_atomics.specs.Surveyed use
    Covers, HasUpdate, IsUpdate, StatementHasUpdate, is_spawn
};

use crate::rewrite::{find_pair, updated};
use mir::{AllStatements, Body, Intrinsic, Preorder, Rvalue, Statement, Ty};

pub(crate) fn is_alone(body: Body<'_>) -> bool
    ensures { result ≡ is_alone (body_of body) }
{
    for statement in AllStatements::new(body) {
        if is_spawn(statement) {
            return false;
        }
    }
    true
}

fn is_spawn(statement: Statement<'_>) -> bool
    ensures { result ≡ is_spawn (statement_of statement) }
{
    matches!(
        statement,
        Statement::Assign(_, Rvalue::Intrinsic(Intrinsic::Spawn, _))
    )
}

/// Adds two variables for each type of integer that is updated.
pub(crate) fn add_variables(body: Body<'_>, more: &mut Vec<Ty>)
    ensures adds { AddsIntegers more.old more.new }
    ensures covers { Covers more.new λ ty. HasUpdate ty (body_of body) }
{
    let mut walk = Preorder::new(body, ());
    'statements: while let Some(statement) = &walk.next_untagged() {
        match statement {
            Statement::Assign(_, rvalue) => add_for_rvalue(rvalue, more),
            Statement::WithWitness(..) => {}
            _ => walk.enter(statement, ()),
        }
    }
}

fn add_for_rvalue(rvalue: &Rvalue<'_>, more: &mut Vec<Ty>)
    ensures adds { AddsIntegers more.old more.new }
    ensures covers {
        (target : ℕ)
        → Covers more.new
            λ ty. StatementHasUpdate ty (statement_of (Statement_variants_.Assign target rvalue.now))
    }
{
    if let Rvalue::Intrinsic(name, _) = rvalue {
        add_for_intrinsic(name, more);
    }
}

fn add_for_intrinsic(name: &Intrinsic<'_>, more: &mut Vec<Ty>)
    ensures adds { AddsIntegers more.old more.new }
    ensures covers { Covers more.new λ ty. IsUpdate ty (intrinsic_of name.now) }
{
    if let Some(ty) = updated(name) {
        if find_pair(more, ty).is_none() {
            more.push(ty);
            more.push(ty);
        }
    }
}
