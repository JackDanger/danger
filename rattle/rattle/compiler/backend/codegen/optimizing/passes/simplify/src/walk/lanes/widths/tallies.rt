// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sums of lanes that are added to a base.

pub mod summed;

ghost { from Rattle.simplify.specs.Walk.Told use WalkOk };
ghost { from Rattle.simplify.specs.Walk.Told.Sides use SidesLive };
ghost { from Rattle.simplify.specs.Walk.Told.Tallies use BaseLive, Based, OnTop, OntoLive };

use crate::walk::lanes::sides;
use crate::walk::lanes::sides::Sides;
use crate::walk::state::Walk;
use machine::Width;
use mid::{BinOp, LaneOp, Operand};

const ADD: LaneOp = LaneOp::Each { op: BinOp::Add };

/// What the sum is added onto, beside what its mate is added onto.
pub fn base_of(w: &Walk, own: Option<Operand>, mate: Option<Operand>) -> Option<Sides>
    requires { WalkOk w.now × OntoLive w.now own }
    ensures { Based w.now own result }
{
    let a = own?;
    let b = match mate {
        Some(b) => b,
        None => a,
    };
    Some(sides::with_mate(w, a, b))
}

/// The sum, on top of what it is added onto.
pub fn on_base(w: &mut Walk, width: Width, base: Option<Sides>, sum: Sides) -> Sides
    requires { WalkOk w.old × SidesLive w.old sum × BaseLive w.old base }
    ensures { OnTop w.old w.new width base sum result }
{
    match base {
        Some(under) => sides::step(w, ADD, width, under, sum),
        None => sum,
    }
}
