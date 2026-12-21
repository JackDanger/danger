// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop that takes several parts a turn into one carried vector joins the parts first, so that
//! the next turn waits for one step.

ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from Rattle.simplify.specs.Walk.Told.Behind use ChainBehind };
ghost { from Rattle.simplify.specs.Walk.Told.Chained use Associates, ChainOf };
ghost { from Rattle.simplify.specs.Walk.Told.Summed use Joined as Joined_ };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::ssa::roles::Role;
use crate::walk::lanes::choosing::masks::defined;
use crate::walk::lanes::widths::tallies::summed;
use crate::walk::lanes::{Line, beside, sides};
use crate::walk::state::{Stage, Walk};
use crate::walk::tables::values::def;
use ids::Label;
use mid::{BLOCKS, BinOp, Cond, Inst, LaneOp, Operand, REGS, Reg};
use mid_func::lanes;
use mid_func::operand::same;

fn associates(op: LaneOp) -> bool
    ensures { T result → Associates op }
{
    match op {
        LaneOp::Each { op: BinOp::Add } => true,
        LaneOp::Each { op: BinOp::And } => true,
        LaneOp::Each { op: BinOp::Or } => true,
        LaneOp::Each { op: BinOp::Xor } => true,
        LaneOp::Choose { cond: Cond::Ult } => true,
        LaneOp::Choose { cond: Cond::Ugt } => true,
        LaneOp::Choose { cond: Cond::Slt } => true,
        LaneOp::Choose { cond: Cond::Sgt } => true,
        _ => false,
    }
}

/// The line is `(onto op x) op y`.
#[derive(Clone, Copy)]
struct Chain {
    onto: Operand,
    x: Operand,
    y: Operand,
}

fn find(w: &Walk, line: Line) -> Option<Chain>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { ChainOf w.now line result }
{
    let inner = defined(w, line.lhs)?;
    if !lanes::same(inner.op, line.op) {
        return None;
    }
    if inner.w != line.w {
        return None;
    }
    Some(Chain {
        onto: inner.lhs,
        x: inner.rhs,
        y: line.rhs,
    })
}

/// The same from the other end: the line is `y op (x op onto)`.
fn find_behind(w: &Walk, line: Line) -> Option<Chain>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { ChainBehind w.now line result }
{
    let inner = defined(w, line.rhs)?;
    if !lanes::same(inner.op, line.op) {
        return None;
    }
    if inner.w != line.w {
        return None;
    }
    Some(Chain {
        onto: inner.rhs,
        x: inner.lhs,
        y: line.lhs,
    })
}

/// Whether the walk is in the loop with this head, and in none inside it.
fn is_in(w: &Walk, head: Label) -> bool {
    let id = w.block.id % BLOCKS as u32;
    w.analyses.loops.is_in(head, Label { id })
}

/// Whether the operand is what the turn before left for this block. Past the loop, the line that
/// took it in stays for the next turn.
pub fn is_carried(w: &Walk, a: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
{
    match def(w.out, &w.t.values, a) {
        Inst::Move {
            src: Operand::Reg { reg },
            ..
        } if (reg.id as usize) < REGS => match w.roles.of[reg.id as usize] {
            Role::Phi { block, .. } => is_in(w, block),
            Role::Value => false,
        },
        _ => false,
    }
}

/// How many of the last rows are read for a line that needs the sum so far.
const BEHIND: u64 = 64;

/// Whether a recent line on lanes reads the word, which then has to be computed anyway.
fn is_read(w: &Walk, word: Operand) -> bool
    requires { WalkOk w.now }
{
    for back in 0..BEHIND {
        let at = (w.out.ninsts as u64).wrapping_sub(back).wrapping_sub(1);
        if let Inst::Lanes { lhs, rhs, .. } = beside::row(w.out, at)
            && (same(lhs, word) || same(rhs, word))
        {
            return true;
        }
    }
    false
}

/// The chain of the line paired with this one, if any, and else `own`.
fn mate_of(w: &Walk, dst: Reg, own: Chain, behind: bool) -> Chain
    requires { WalkOk w.now }
{
    let Some(other) = beside::mate(w, dst) else {
        return own;
    };
    let found = if behind {
        find_behind(w, other)
    } else {
        find(w, other)
    };
    match found {
        Some(found) => found,
        None => own,
    }
}

/// The value of a line that takes a second part into a carried vector.
fn rejoined(w: &mut Walk, dst: Reg, line: Line) -> Option<Operand>
    requires { WalkOk w.old × Live (out_of w.old) line.lhs × Live (out_of w.old) line.rhs }
    ensures { Joined_ w.old w.new dst line result }
{
    if w.stage != Stage::Last || !associates(line.op) {
        return None;
    }
    let own = find(w, line)?;
    if !is_carried(w, own.onto) || is_read(w, line.lhs) {
        return None;
    }
    let mate = mate_of(w, dst, own, false);
    let onto = sides::with_mate(w, own.onto, mate.onto);
    let xs = sides::with_mate(w, own.x, mate.x);
    let ys = sides::with_mate(w, own.y, mate.y);
    let parts = sides::step(w, line.op, line.w, xs, ys);
    Some(sides::step(w, line.op, line.w, onto, parts).own)
}

/// The same for parts that are taken away, which add up first.
fn lessened(w: &mut Walk, dst: Reg, line: Line) -> Option<Operand>
    requires { WalkOk w.old × Live (out_of w.old) line.lhs × Live (out_of w.old) line.rhs }
    ensures { Joined_ w.old w.new dst line result }
{
    let add = LaneOp::Each { op: BinOp::Add };
    let LaneOp::Each { op: BinOp::Sub } = line.op else {
        return None;
    };
    if w.stage != Stage::Last || !lanes::has(&w.t.lanes, add, line.w) {
        return None;
    }
    let own = find(w, line)?;
    if !is_carried(w, own.onto) || is_read(w, line.lhs) {
        return None;
    }
    let mate = mate_of(w, dst, own, false);
    let onto = sides::with_mate(w, own.onto, mate.onto);
    let xs = sides::with_mate(w, own.x, mate.x);
    let ys = sides::with_mate(w, own.y, mate.y);
    let parts = sides::step(w, add, line.w, xs, ys);
    Some(sides::step(w, line.op, line.w, onto, parts).own)
}

/// The same where the carried vector is on the right.
fn rejoined_behind(w: &mut Walk, dst: Reg, line: Line) -> Option<Operand>
    requires { WalkOk w.old × Live (out_of w.old) line.lhs × Live (out_of w.old) line.rhs }
    ensures { Joined_ w.old w.new dst line result }
{
    if w.stage != Stage::Last || !associates(line.op) {
        return None;
    }
    let own = find_behind(w, line)?;
    if !is_carried(w, own.onto) || is_carried(w, own.x) || is_read(w, line.rhs) {
        return None;
    }
    let mate = mate_of(w, dst, own, true);
    let onto = sides::with_mate(w, own.onto, mate.onto);
    let xs = sides::with_mate(w, own.x, mate.x);
    let ys = sides::with_mate(w, own.y, mate.y);
    let parts = sides::step(w, line.op, line.w, ys, xs);
    Some(sides::step(w, line.op, line.w, parts, onto).own)
}

/// The value of a line whose two parts join before they are taken in.
pub fn joined(w: &mut Walk, dst: Reg, line: Line) -> Option<Operand>
    requires { WalkOk w.old × Live (out_of w.old) line.lhs × Live (out_of w.old) line.rhs }
    ensures { Joined_ w.old w.new dst line result }
{
    if let Some(value) = summed::joined(w, dst, line) {
        return Some(value);
    }
    if let Some(value) = rejoined(w, dst, line) {
        return Some(value);
    }
    if let Some(value) = lessened(w, dst, line) {
        return Some(value);
    }
    rejoined_behind(w, dst, line)
}
