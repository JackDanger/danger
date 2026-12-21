// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests, once for each function, that the passes can start from it.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Meaning use vector_op_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use IsTyped };
ghost { from Rattle.mir_optimizer.specs.Propagating.Facts use Every };
ghost { from Rattle.mir_optimizer.specs.Traversal.Scoping use IsScoped, NamesOnly, below };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Taming use
    IsPlain, IsTame, IsTameInside, IsTameStatement, IsWalkable
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use IsLanewise };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::reads::{add_mentions, add_passed};
use crate::table::Table;
use crate::typing::{count_terms, header_is_in, statement_is_in};
use crate::uses::works_on_lanes;
use mir::{Body, Entry, Function, Local, Preorder, Statement, VectorOp};

/// Whether the function is no coroutine, has each local and term that it names, its terms are in
/// order, each exit has its target, and no statement is one that the optimizer leaves alone.
pub fn can_enter(function: &Function<'_>) -> bool
    ensures { IsTrue result → IsWalkable function.now }
{
    let own = Counts {
        locals: count_locals(function),
        terms: count_terms(function),
    };
    header_is_in(function, own.terms)
        & is_plain(function)
        & fits(function.body.clone(), own, 0, &mut Table::new())
}

#[derive(Clone, Copy)]
struct Counts {
    locals: u64,
    terms: u64,
}

fn count_locals(function: &Function<'_>) -> u64
    ensures { result ≤ length function.now.parameters + length function.now.variables }
{
    (function.parameters.len() as u64).saturating_add(function.variables.len() as u64)
}

pub fn is_plain(function: &Function<'_>) -> bool
    ensures { IsTrue result → IsPlain function.now }
{
    match &function.entry {
        Entry::Start => true,
        Entry::Resume(..) => false,
    }
}

fn fits(body: Body<'_>, own: Counts, depth: u32, named: &mut Table<Local>) -> bool
    ensures scoped { IsTrue result → IsScoped own.locals (body_of body) }
    ensures typed { IsTrue result → IsTyped own.terms (body_of body) }
    ensures tame { IsTrue result → IsTame depth (body_of body) }
{
    let mut left = Preorder::new(body, depth);
    while let Some(statement) = &left.next_untagged() {
        let has_names = names_below(statement, own.locals, named);
        if !(has_names & statement_is_in(statement, own.terms)) {
            return false;
        }
        let Some(inner) = depth_inside(statement, left.tag()) else {
            return false;
        };
        left.enter(statement, inner);
    }
    true
}

/// The depth of the statement's bodies, unless the statement itself is refused.
#[inline]
fn depth_inside(statement: &Statement<'_>, depth: u32) -> Option<u32>
    ensures {
        IfSome result λ inner.
          IsTameInside inner (statement_of statement.now)
          → IsTameStatement depth (statement_of statement.now)
    }
{
    match statement {
        Statement::Block(_) | Statement::Loop(_) => Some(depth.saturating_add(1)),
        Statement::Exit(levels) if *levels >= depth => None,
        Statement::Vector(_, operation) if !is_lanewise(operation) => None,
        Statement::ReadConstant(..) | Statement::WithWitness(..) => None,
        _ => Some(depth),
    }
}

/// Any other faults.
fn is_lanewise(operation: &VectorOp<'_>) -> bool
    ensures { IsTrue result → IsLanewise (vector_op_of operation.now) }
{
    match operation {
        VectorOp::EachLane(lane) | VectorOp::AllOnesIf(lane) => works_on_lanes(lane),
        _ => true,
    }
}

fn names_below(statement: &Statement<'_>, count: u64, named: &mut Table<Local>) -> bool
    ensures { IsTrue result → NamesOnly (below count) (statement_of statement.now) }
{
    named.truncate(0);
    add_mentions(statement, named);
    add_passed(statement, named);
    are_below(named, count)
}

fn are_below(locals: &Table<Local>, count: u64) -> bool
    ensures { IsTrue result → Every (below count) locals.now }
{
    for index in 0..locals.len() {
        if locals.item(index) as u64 >= count {
            return false;
        }
    }
    true
}
