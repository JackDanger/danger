// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks a function against its source by the plan, from the last block to the first: a block that
//! goes on with a block of the source comes after those that lead to it.

pub mod alike;
mod ends;
pub mod facts;
mod lines;
pub mod room;

ghost { from Rattle.mid.specs.Graph use graph };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Variants use a_place_rest };
ghost { from Rattle.simplify.specs.Checks.Versions use Checked, Ends, Goes, Later, Whole };
ghost { from Rattle.simplify.types use motion-versions-plan-Place as Place };
ghost { from Rattle.versions_theory.specs.Versioned use Versioned };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::motion::versions::plan::{Place, Plan};
use check_reshape::equal;
use facts::Alive;
use ids::Label;
use mid::Func;

#[derive(Drop)]
pub struct Sides<'a> {
    pub source: &'a Func,
    pub target: &'a Func,
    pub plan: &'a Plan,
    /// The block of the target that is checked.
    pub block: usize,
}

/// The end of the rows that are not the test's.
fn stop_of(s: &Sides) -> Option<usize>
    requires { Later s.now }
    ensures { Ends s.now result }
{
    let insts = s.target.blocks[s.block].insts;
    let end = (insts.first + insts.len) as usize;
    match s.plan.claims[s.block].measures {
        None => Some(end),
        Some(_) if insts.len >= ends::MEASURE => Some(end - ends::MEASURE as usize),
        Some(_) => None,
    }
}

/// Whether the block goes on from the row of the source's block as that does.
fn rest_holds(s: &Sides, block: Label, row: u32) -> bool
    requires { Later s.now }
    ensures { T result → Whole s.now (a_place_rest block row) }
{
    if block.id as usize >= s.source.nblocks {
        return false;
    }
    let insts = s.source.blocks[block.id as usize].insts;
    if row < insts.first || row > insts.first + insts.len {
        return false;
    }
    let Some(stop) = stop_of(s) else {
        return false;
    };
    let Some(mut alive) = Alive::claimed(&s.plan.claims[s.block]) else {
        return false;
    };
    let Some(at) = lines::both(s, &mut alive, block, row, stop) else {
        return false;
    };
    match s.plan.claims[s.block].measures {
        Some(k) => ends::measured(s, &alive, Place::Rest { block, row: at }, stop, k),
        None => at == insts.first + insts.len && ends::alike(s, &alive, block),
    }
}

/// Whether the block only loads and tests on the way to the source's block.
fn guard_holds(s: &Sides, block: Label) -> bool
    requires { Later s.now }
    ensures { T result → Whole s.now (Place.Before block) }
{
    let Some(stop) = stop_of(s) else {
        return false;
    };
    let Some(mut alive) = Alive::claimed(&s.plan.claims[s.block]) else {
        return false;
    };
    if !lines::adds(s, &mut alive, stop) {
        return false;
    }
    let place = Place::Before { block };
    match s.plan.claims[s.block].measures {
        Some(k) => ends::measured(s, &alive, place, stop, k),
        None => ends::leaves(s, &alive, place),
    }
}

fn block_holds(s: &Sides) -> bool
    requires { Later s.now }
    ensures { T result → Checked s.now.source.now s.now.target.now s.now.plan.now s.now.block }
{
    match s.plan.claims[s.block].place {
        Place::Nowhere => true,
        Place::Start { block } => {
            (block.id as usize) < s.source.nblocks
                && rest_holds(s, block, s.source.blocks[block.id as usize].insts.first)
        }
        Place::Rest { block, row } => rest_holds(s, block, row),
        Place::Before { block } => guard_holds(s, block),
    }
}

fn starts_bare(plan: &Plan) -> bool
    ensures { T result → Goes plan.now }
{
    let claim = &plan.claims[0];
    match claim.place {
        Place::Start { block } => block.id == 0 && claim.mask == 0,
        _ => false,
    }
}

pub fn holds(source: &Func, target: &Func, plan: &Plan) -> bool
    requires { Good source.now × Good target.now }
    ensures { T result → Versioned (graph source.now) (graph target.now) }
{
    if source.area != target.area || !starts_bare(plan) {
        return false;
    }
    if !equal::results(source, target, source.params, target.params) {
        return false;
    }
    let mut block = target.nblocks;
    while block > 0 {
        block -= 1;
        let sides = Sides {
            source,
            target,
            plan,
            block,
        };
        if !block_holds(&sides) {
            return false;
        }
    }
    true
}
