// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lines that part words into their halves, or join halves into words.

ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from Rattle.simplify.specs.Walk.Told.Units use SameIf };

use crate::walk::lanes::Line;
use crate::walk::lanes::widths::long::moved_from;
use crate::walk::lanes::widths::packs::spread;
use crate::walk::state::Walk;
use machine::Width;
use mid::{BinOp, LaneOp, VectorOp};
use mid_func::lanes;

const NARROW: LaneOp = LaneOp::Vector {
    op: VectorOp::Narrow,
};

const ODD: LaneOp = LaneOp::Pick { low: 1, high: 3 };

const SHL: LaneOp = LaneOp::Vector { op: VectorOp::Shl };

const SHR: LaneOp = LaneOp::Vector { op: VectorOp::Shr };

const OR: LaneOp = LaneOp::Each { op: BinOp::Or };

/// The low halves of words that were shifted down by 32 are the high halves of what was shifted.
pub fn upper(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    if !lanes::same(line.op, NARROW) || line.w != Width::W32 {
        return None;
    }
    if !lanes::has(&w.t.lanes, ODD, Width::W32) {
        return None;
    }
    let lhs = moved_from(w, line.lhs, SHR)?;
    let rhs = moved_from(w, line.rhs, SHR)?;
    Some(Line {
        op: ODD,
        w: Width::W32,
        lhs,
        rhs,
    })
}

/// The zip whose upper lane the first operand holds, shifted up, and whose lower one the second.
fn zipped(w: &Walk, line: Line, high: bool) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    if !lanes::same(line.op, OR) {
        return None;
    }
    let op = if high {
        VectorOp::ZipHigh
    } else {
        VectorOp::ZipLow
    };
    let raised = moved_from(w, line.lhs, SHL)?;
    let lhs = spread(w, op, Width::W32, line.rhs)?;
    let rhs = spread(w, op, Width::W32, raised)?;
    Some(Line {
        op: LaneOp::Vector { op },
        w: Width::W32,
        lhs,
        rhs,
    })
}

fn either_zip(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    if let Some(found) = zipped(w, line, false) {
        return Some(found);
    }
    zipped(w, line, true)
}

/// A lane of 32 bits beside 0, under another that was shifted up, is the zip of their words.
pub fn joined(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    if !lanes::same(line.op, OR) {
        return None;
    }
    if let Some(found) = either_zip(w, line) {
        return Some(found);
    }
    let turned = Line {
        op: line.op,
        w: line.w,
        lhs: line.rhs,
        rhs: line.lhs,
    };
    either_zip(w, turned)
}
