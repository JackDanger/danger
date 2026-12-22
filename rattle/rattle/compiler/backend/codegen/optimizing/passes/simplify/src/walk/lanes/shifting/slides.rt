// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `Or` of two shifts, or a pick, that takes eight neighboring bytes from two words.

ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of, values_of };
ghost {
  from Rattle.simplify.specs.Walk.Told.Units use PicksMiddle, SameIf, Shifted as Shifted_, Slides
};
ghost { from Rattle.simplify.specs.Walk.Values use InTable };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::lanes::choosing::masks::defined;
use crate::walk::lanes::{Line, beside};
use crate::walk::state::Walk;
use machine::Width;
use mid::{BinOp, LaneOp, Operand, Reg, VectorOp};
use mid_func::lanes;
use mid_func::operand::same;

/// The count by which the line shifts a whole word, if it is an `op`.
fn count(line: Line, op: VectorOp) -> Option<u64>
    ensures { Shifted_ line op result }
{
    match line.rhs {
        Operand::Imm { bits }
            if lanes::same(line.op, LaneOp::Vector { op }) && line.w == Width::W64 => Some(bits),
        _ => None,
    }
}

fn of_shifts(down: Line, up: Line) -> Option<Line>
    ensures { Slides down up result }
{
    let Some(bits) = count(down, VectorOp::Shr) else {
        return None;
    };
    let Some(rest) = count(up, VectorOp::Shl) else {
        return None;
    };
    if bits == 0 || bits >= 64 || bits % 8 != 0 || rest != 64 - bits {
        return None;
    }
    Some(Line {
        op: LaneOp::Slide {
            skip: (bits / 8) as u8,
        },
        w: Width::W64,
        lhs: down.lhs,
        rhs: up.lhs,
    })
}

/// Whether the pick takes the middle of its two words. Either lane serves of a word whose two lanes
/// are one number.
fn picks_middle(w: &Walk, line: Line) -> bool
    requires { WalkOk w.now × InTable line.lhs }
    ensures { T result → PicksMiddle (values_of w.now) line }
{
    let LaneOp::Pick { low, high: 2 } = line.op else {
        return false;
    };
    if low == 1 {
        return true;
    }
    let k = w.t.values.known_of(line.lhs);
    low == 0 && k.is_exact() && k.lo >> 32 == k.lo & 0xFFFF_FFFF
}

/// The slide by 4 bytes that a pick is, where the line beside it slides over the next word.
pub fn of_pick(w: &Walk, dst: Reg, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    let op = LaneOp::Slide { skip: 4 };
    if !picks_middle(w, line) || !lanes::has(&w.t.lanes, op, Width::W64) {
        return None;
    }
    let other = beside::mate(w, dst)?;
    let follow = if beside::comes_second(w, dst) {
        same(line.lhs, other.rhs)
    } else {
        same(line.rhs, other.lhs)
    };
    if !picks_middle(w, other) || !follow || same(line.lhs, line.rhs) {
        return None;
    }
    Some(Line {
        op,
        w: Width::W64,
        ..line
    })
}

/// The slide that the line is, where the line beside it, if there is one, slides over the next word
/// or is no slide. Two slides over other words cost more shuffles than the shifts do.
pub fn slid_with_mate(w: &Walk, dst: Reg, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    let found = slid(w, line)?;
    let Some(other) = beside::mate(w, dst) else {
        return Some(found);
    };
    let Some(theirs) = slid(w, other) else {
        return Some(found);
    };
    if same(found.rhs, theirs.lhs) || same(found.lhs, theirs.rhs) {
        Some(found)
    } else {
        None
    }
}

fn slid(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    let is_or = lanes::same(line.op, LaneOp::Each { op: BinOp::Or });
    // A set has one bit for all slides.
    if !is_or || !lanes::has(&w.t.lanes, LaneOp::Slide { skip: 1 }, Width::W64) {
        return None;
    }
    let Some(first) = defined(w, line.lhs) else {
        return None;
    };
    let Some(second) = defined(w, line.rhs) else {
        return None;
    };
    // A rotation of one word stays two shifts, which work on both words of a register.
    if same(first.lhs, second.lhs) {
        return None;
    }
    if let Some(found) = of_shifts(first, second) {
        return Some(found);
    }
    of_shifts(second, first)
}
