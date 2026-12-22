// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A product of lanes by a number next to a power of two, as a shift and a sum.

ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from Rattle.simplify.specs.Walk.Told.Sides use Divided as Divided_ };

use crate::walk::lanes::divided::each_lane;
use crate::walk::lanes::sides::{shift, step, with_mate};
use crate::walk::lanes::{Line, beside};
use crate::walk::state::{Stage, Walk};
use machine::Width;
use mid::{BinOp, LaneOp, Operand, Reg, VectorOp};
use mid_func::lanes;
use support::word;

const MUL: LaneOp = LaneOp::Each { op: BinOp::Mul };

const ADD: LaneOp = LaneOp::Each { op: BinOp::Add };

const SUB: LaneOp = LaneOp::Each { op: BinOp::Sub };

/// The lines that multiply lanes of 32 or 64 bits by the number in each lane of the second word.
pub fn scaled(w: &mut Walk, dst: Reg, line: Line) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) line.lhs
        × Live (out_of w.old) line.rhs
    }
    ensures { Divided_ w.old w.new dst line result }
{
    let wide = line.w == Width::W32 || line.w == Width::W64;
    if !lanes::same(line.op, MUL) || !wide || w.stage == Stage::Early {
        return None;
    }
    let c = each_lane(w, line.w, line.rhs)?;
    let other = match beside::mate(w, dst) {
        Some(other) => other,
        None => line,
    };
    let a = with_mate(w, line.lhs, other.lhs);
    let b = with_mate(w, line.rhs, other.rhs);
    if each_lane(w, line.w, b.mate) != Some(c) || c < 2 {
        return None;
    }
    if u64::count_ones(c) == 1 {
        return Some(shift(w, VectorOp::Shl, line.w, a, u64::trailing_zeros(c)).own);
    }
    if u64::count_ones(c - 1) == 1 {
        let up = shift(w, VectorOp::Shl, line.w, a, u64::trailing_zeros(c - 1));
        return Some(step(w, ADD, line.w, up, a).own);
    }
    if c < word::mask(line.w) && u64::count_ones(c + 1) == 1 {
        let up = shift(w, VectorOp::Shl, line.w, a, u64::trailing_zeros(c + 1));
        return Some(step(w, SUB, line.w, up, a).own);
    }
    None
}
