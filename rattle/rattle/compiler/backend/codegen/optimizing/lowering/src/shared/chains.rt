// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The ways in which a function nests storage of open types.

ghost { from Rattle.limits.specs.TheConstants use MAX_SHARED_BUFFERS };
ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Chains use
    AreFilled, FindsChains, IsCovered, IsOuterPart, body_chains
};
ghost { from Rattle.to_mid.specs.Internal.Shared.Searching use Enters, EntersArm, SearchesBody };
ghost { from Rattle.to_mid.specs.Internal.Shared.Wrapping use AreLight, chains_of };
ghost { from RattleLemmas.Tests use IsTrue };

use super::open_term;
use super::wrapper::{Chain, inside};
use layout::Layouts;
use limits::MAX_SHARED_BUFFERS;
use mir::{Arm, Body, Function, List, Statement, TermIndex, Walk};

pub(super) fn find(layouts: &Layouts<'_>, function: &Function<'_>) -> Vec<Chain>
    ensures {
        FindsChains MAX_SHARED_BUFFERS
          (body_chains layouts.now [] (body_of function.now.body))
          [] result
    }
{
    let mut chains = Vec::new();
    in_body(layouts, function.body.clone(), &mut chains);
    chains
}

/// What a statement still has to do when its current body ends.
#[derive(Drop)]
enum Scope<'a> {
    Nothing,
    /// Storage of an open type, with the chain around it.
    Storage(Chain),
    /// The remaining arms, which the switch's last body follows.
    Arms(List<'a, Arm<'a>>),
}

fn in_body(layouts: &Layouts<'_>, body: Body<'_>, chains: &mut Vec<Chain>)
    ensures { SearchesBody layouts.now [] (body_of body) chains.old chains.new }
{
    let mut given = Chain { terms: Vec::new() };
    let mut walk = Walk::new(body);
    'walk: loop {
        if let Some(statement) = walk.next() {
            enter(layouts, statement, &mut given, &mut walk);
            continue;
        }
        match walk.leave() {
            Some(Scope::Nothing) => {}
            Some(Scope::Storage(outer)) => add(chains, std::mem::replace(&mut given, outer)),
            Some(Scope::Arms(arms)) => enter_arm(arms, &mut walk),
            None => return,
        }
    }
}

/// Enters bodies in reverse, because the walk reads the newest first.
fn enter<'a>(
    layouts: &Layouts<'_>,
    statement: Statement<'a>,
    given: &mut Chain,
    walk: &mut Walk<'a, Scope<'a>>,
)
    ensures {
        Enters layouts.now (statement_of statement) given.old given.new walk.old walk.new
    }
{
    match statement {
        Statement::WithStorage(_, ty, body) => match open_term(layouts, ty) {
            Some(term) => {
                let chain = inside(&given.terms, term);
                walk.enter(body, Scope::Storage(std::mem::replace(given, chain)));
            }
            None => walk.enter(body, Scope::Nothing),
        },
        Statement::Cond(_, on_true, on_false) => {
            walk.enter(on_false, Scope::Nothing);
            walk.enter(on_true, Scope::Nothing);
        }
        Statement::Switch(_, arms, otherwise) => {
            walk.enter(otherwise, Scope::Nothing);
            enter_arm(arms, walk);
        }
        Statement::Block(body) | Statement::Loop(body) => walk.enter(body, Scope::Nothing),
        _ => {}
    }
}

fn enter_arm<'a>(mut arms: List<'a, Arm<'a>>, walk: &mut Walk<'a, Scope<'a>>)
    ensures { EntersArm arms walk.old walk.new }
{
    if let Some(Arm { body, .. }) = arms.next() {
        walk.enter(body, Scope::Arms(arms));
    }
}

/// A chain that goes deeper has room for this one. A function with too many is declined.
fn add(chains: &mut Vec<Chain>, chain: Chain)
    ensures {
        0 < length chain.terms
        → FindsChains MAX_SHARED_BUFFERS [ chain.terms ] chains.old chains.new
    }
{
    if chains.len() <= MAX_SHARED_BUFFERS && !is_covered(chains, &chain.terms) {
        chains.push(chain);
    }
}

/// Whether they have at most `MAX_SHARED_BUFFERS` terms in all, and none is too deep.
pub(super) fn are_few(chains: &[Chain]) -> bool
    ensures count { IsTrue result → AreFilled chains.now → length chains.now ≤ MAX_SHARED_BUFFERS }
    ensures weight { IsTrue result → AreFilled chains.now → AreLight chains.now }
{
    if !are_shallow(chains) {
        return false;
    }
    let mut count: usize = 0;
    for chain in chains {
        if chain.terms.len() > MAX_SHARED_BUFFERS - count {
            return false;
        }
        count += chain.terms.len();
    }
    true
}

/// Each storage measures those around it again, so the code grows with the square of the depth.
const MAX_DEPTH: usize = 512;

fn are_shallow(chains: &[Chain]) -> bool {
    for chain in chains {
        if chain.terms.len() > MAX_DEPTH {
            return false;
        }
    }
    true
}

fn is_covered(chains: &[Chain], chain: &[TermIndex]) -> bool
    ensures { IsTrue result → IsCovered (chains_of chains.now) chain.now }
{
    for other in chains {
        if is_outer_part(chain, &other.terms) {
            return true;
        }
    }
    false
}

fn is_outer_part(part: &[TermIndex], whole: &[TermIndex]) -> bool
    ensures { IsTrue result → IsOuterPart part.now whole.now }
{
    whole.ends_with(part)
}
