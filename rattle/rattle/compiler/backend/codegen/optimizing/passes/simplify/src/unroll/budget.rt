// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What unrolling may cost a function, and which loops come first when that runs short.

ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.simplify.specs.TheConstants use unroll-counted-PLANS as PLANS };

use crate::analyses::Analyses;
use crate::unroll::counted::{Guard, MAX_FULL_COST, Tables, Unrolling};
use ids::Label;

/// Counts the last plan, whose loop has this head.
pub fn note_growth(t: &mut Tables, head: Label)
    requires { (0 < t.old.nplans) × (t.old.nplans ≤ PLANS) × (head.id < BLOCKS) }
    ensures { (t.new.nplans ≡ t.old.nplans) × (t.new.nmembers ≡ t.old.nmembers) }
{
    let plan = &t.plans[t.nplans - 1];
    let is_twice = plan.sides.len > 0 && matches!(plan.guard, Guard::None);
    let copies = plan.copies.saturating_mul(if is_twice { 2 } else { 1 });
    let cost = copies.saturating_mul(t.measures[head.id as usize].cost);
    let counted = if cost < MAX_FULL_COST {
        cost
    } else {
        MAX_FULL_COST
    };
    t.grown = t.grown.saturating_add(counted);
}

/// Whether the loop leaves what is left of the growth to hotter code, since its copies would run
/// once.
pub fn yields(a: &Analyses, t: &Tables, head: Label, kind: Unrolling) -> bool
    requires { head.id < BLOCKS }
{
    t.grown > t.allowed && kind != Unrolling::Partial && a.loops.depth[head.id as usize] < 2
}
