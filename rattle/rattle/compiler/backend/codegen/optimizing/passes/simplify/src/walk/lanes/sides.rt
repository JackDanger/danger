// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A rule that writes several lines writes each for the word in hand and for its mate, side by
//! side, so that selection can still join them. When the walk reaches the mate, its lines are at
//! hand.

ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost {
  from Rattle.simplify.specs.Walk.Told.Sides use
    Numbered, Shifts, SidesLive, Steps, StepsBoth, WithMate
};

use crate::walk::lanes::{Line, moved, numbered};
use crate::walk::state::{Dest, Walk};
use machine::Width;
use mid::{LaneOp, Operand, VectorOp};
use mid_func::operand::{imm, reg, same};

#[derive(Clone, Copy)]
pub struct Sides {
    pub own: Operand,
    pub mate: Operand,
}

/// The word beside what its mate reads, if a row above gives that.
pub fn with_mate(w: &Walk, own: Operand, mate: Operand) -> Sides
    requires { WalkOk w.now × Live (out_of w.now) own }
    ensures { WithMate w.now own result }
{
    if w.t.table.holds(&w.analyses.dom, mate, w.block) {
        return Sides { own, mate };
    }
    Sides { own, mate: own }
}

pub fn number(w: &mut Walk, bits: u64) -> Sides
    requires { WalkOk w.old }
    ensures { Numbered w.old w.new bits result }
{
    let own = reg(moved(w, Dest::Fresh, imm(bits)));
    Sides { own, mate: own }
}

pub fn step(w: &mut Walk, op: LaneOp, width: Width, a: Sides, b: Sides) -> Sides
    requires { WalkOk w.old × SidesLive w.old a × SidesLive w.old b }
    ensures { Steps w.old w.new op width a b result }
{
    let line = Line {
        op,
        w: width,
        lhs: a.own,
        rhs: b.own,
    };
    let own = numbered(w, Dest::Fresh, line);
    if same(a.own, a.mate) && same(b.own, b.mate) {
        return Sides { own, mate: own };
    }
    let other = Line {
        op,
        w: width,
        lhs: a.mate,
        rhs: b.mate,
    };
    let mate = numbered(w, Dest::Fresh, other);
    Sides { own, mate }
}

/// The same where what follows reads the mate's word too: the rows name one line for like operands.
pub fn step_both(w: &mut Walk, op: LaneOp, width: Width, a: Sides, b: Sides) -> Sides
    requires { WalkOk w.old × SidesLive w.old a × SidesLive w.old b }
    ensures { StepsBoth w.old w.new op width a b result }
{
    let line = Line {
        op,
        w: width,
        lhs: a.own,
        rhs: b.own,
    };
    let own = numbered(w, Dest::Fresh, line);
    let other = Line {
        op,
        w: width,
        lhs: a.mate,
        rhs: b.mate,
    };
    let mate = numbered(w, Dest::Fresh, other);
    Sides { own, mate }
}

pub fn shift(w: &mut Walk, op: VectorOp, width: Width, a: Sides, count: u32) -> Sides
    requires { WalkOk w.old × SidesLive w.old a }
    ensures { Shifts w.old w.new op width a count result }
{
    if count == 0 {
        return a;
    }
    let own = imm(count as u64);
    step(w, LaneOp::Vector { op }, width, a, Sides { own, mate: own })
}
