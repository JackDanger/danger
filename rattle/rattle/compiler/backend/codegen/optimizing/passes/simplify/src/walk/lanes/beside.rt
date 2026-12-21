// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The line on the other word of a vector register. A rule that removes one line of such a pair
//! costs more than it saves, so the rules ask here first. No answer needs to be right.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from Rattle.simplify.specs.Walk.Told.Units use Named };
ghost { from Rattle.simplify.specs.Walk.Values use InTable };

use crate::walk::lanes::Line;
use crate::walk::lanes::places::Mate;
use crate::walk::state::Walk;
use machine::Width;
use mid::{Addr, BLOCKS, Func, INSTS, Inst, LaneOp, Operand, Reg, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, reg, same, same_start};

/// Longer blocks are not searched.
const MAX_ROWS: u32 = 2048;

fn is_pick(op: LaneOp) -> bool {
    match op {
        LaneOp::Pick { .. } => true,
        _ => false,
    }
}

/// Whether two such lines on the same words are one instruction that fills a register.
fn fills_both(op: LaneOp) -> bool {
    match op {
        LaneOp::Pick { .. } => true,
        LaneOp::Vector { op } => op == VectorOp::Pack || op == VectorOp::PackSigned,
        _ => false,
    }
}

pub fn are_alike(first: Inst, second: Inst) -> bool {
    if let Inst::Lanes { op, w, .. } = first {
        if let Inst::Lanes {
            op: other,
            w: width,
            ..
        } = second
        {
            return w == width && (lanes::same(op, other) || is_pick(op) && is_pick(other));
        }
    }
    false
}

fn writes(inst: Inst, r: Reg) -> bool {
    match inst {
        Inst::Lanes { dst, .. } => dst.id == r.id,
        _ => false,
    }
}

/// How many rows may lie between two stores of one value.
const NEAR: u64 = 8;

fn stores_next(f: &Func, at: u64, end: u64, low: Addr) -> bool
    requires { Sized f.now }
{
    for next in at..end.min(at.saturating_add(NEAR)) {
        if let Inst::Store {
            w: Width::W64,
            addr,
            ..
        } = row(f, next)
            && same_start(low, addr)
            && low.disp as i64 + 8 == addr.disp as i64
        {
            return true;
        }
    }
    false
}

/// Whether a block of a loop stores neighboring words. The first store would keep the second word's
/// loads narrow, so they wait for `sink::merged`.
pub fn stores_two_words(w: &Walk) -> bool
    requires { WalkOk w.now }
{
    let b = w.block.id as usize % BLOCKS;
    let rows = w.f.blocks[b].insts;
    if w.analyses.loops.depth[b] == 0 || rows.len > MAX_ROWS {
        return false;
    }
    let end = rows.first as u64 + rows.len as u64;
    for at in rows.first as u64..end {
        if let Inst::Store {
            w: Width::W64,
            addr,
            ..
        } = row(w.f, at)
            && stores_next(w.f, at, end, addr)
        {
            return true;
        }
    }
    false
}

pub fn row(f: &Func, at: u64) -> Inst
    requires { Sized f.now }
{
    if at < INSTS as u64 && (at as usize) < f.ninsts {
        f.insts[at as usize]
    } else {
        Inst::Nop
    }
}

/// The operand under the names of now. A register that the function lacks reads as 0: no function
/// that passed its checks has one.
pub fn renamed(w: &Walk, a: Operand) -> Operand
    requires { WalkOk w.now }
    ensures { InTable result × Live (out_of w.now) result }
{
    let Operand::Reg { reg: r } = a else {
        return a;
    };
    if r.id as usize >= w.f.nregs {
        return imm(0);
    }
    reg(w.t.values.names[r.id as usize])
}

fn line_of(walk: &Walk, inst: Inst) -> Option<Line>
    requires { WalkOk walk.now }
    ensures { Named walk.now result }
{
    let Inst::Lanes {
        op,
        w,
        lhs,
        rhs,
        ..
    } = inst
    else {
        return None;
    };
    let lhs = renamed(walk, lhs);
    let rhs = renamed(walk, rhs);
    Some(Line { op, w, lhs, rhs })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Where {
    Before,
    Either,
}

/// The mate of the line that writes `dst`, or `Nop`. Like lines pair off in order.
fn mate_row(w: &Walk, dst: Reg, at: Where) -> Inst
    requires { WalkOk w.now }
{
    match w.t.places.mate_of(dst) {
        Mate::Above { row: other } => row(w.f, other as u64),
        Mate::Below { row: other } if at == Where::Either => row(w.f, other as u64),
        _ => Inst::Nop,
    }
}

/// The mate of the line that writes `dst`, with its operands as the output names them.
pub fn mate(w: &Walk, dst: Reg) -> Option<Line>
    requires { WalkOk w.now }
    ensures { Named w.now result }
{
    line_of(w, mate_row(w, dst, Where::Either))
}

/// Whether the mate of the line that writes `dst` stands before it.
pub fn comes_second(w: &Walk, dst: Reg) -> bool
    requires { WalkOk w.now }
{
    match mate_row(w, dst, Where::Before) {
        Inst::Nop => false,
        _ => true,
    }
}

/// How many lines of the same kind `later` reads.
const AHEAD: u32 = 8;

/// A line of the same kind among the next rows of the block whose second operand is `rhs`.
pub fn later(w: &Walk, dst: Reg, rhs: Operand) -> Option<Line>
    requires { WalkOk w.now }
    ensures { Named w.now result }
{
    if w.block.id as usize >= BLOCKS {
        return None;
    }
    let insts = w.f.blocks[w.block.id as usize].insts;
    if insts.len > MAX_ROWS {
        return None;
    }
    let mut own = Inst::Nop;
    let mut left = AHEAD;
    for k in 0..insts.len {
        let inst = row(w.f, insts.first as u64 + k as u64);
        if writes(inst, dst) {
            own = inst;
        } else if are_alike(own, inst) {
            if left == 0 {
                return None;
            }
            left -= 1;
            if let Some(line) = line_of(w, inst) {
                if same(line.rhs, rhs) {
                    return Some(line);
                }
            }
        }
    }
    None
}

/// Whether the line and its mate have one word of counts. A shift by a number has one count for
/// both words of a register, so lines with two words of counts stay shifts by lane.
pub fn counts_alike(w: &Walk, dst: Reg, line: Line) -> bool
    requires { WalkOk w.now × InTable line.rhs }
{
    let Some(other) = mate(w, dst) else {
        return true;
    };
    let here = w.t.values.known_of(line.rhs);
    let there = w.t.values.known_of(other.rhs);
    there.is_exact() && here.is_exact() && there.lo == here.lo
}

/// Whether the last row of the output stands for the line.
fn was_just_written(w: &Walk, inst: Inst) -> bool
    requires { WalkOk w.now }
{
    let Inst::Lanes { dst, .. } = inst else {
        return false;
    };
    let Operand::Reg { reg: name } = renamed(w, reg(dst)) else {
        return false;
    };
    w.out.ninsts > 0 && writes(row(w.out, w.out.ninsts as u64 - 1), name)
}

/// Whether to write the line although its result may be at hand: it and its mate fill a register
/// from the same words, or its mate was just written, on other words. Selection joins four look-ups
/// only where nothing else reads them, so none is shared.
pub fn goes_with_mate(w: &Walk, dst: Reg, line: Line) -> bool
    requires { WalkOk w.now }
{
    if let LaneOp::Lookup { .. } = line.op {
        return true;
    }
    let fills = fills_both(line.op);
    let at = if fills { Where::Either } else { Where::Before };
    let inst = mate_row(w, dst, at);
    let Some(other) = line_of(w, inst) else {
        return false;
    };
    if same(other.lhs, line.lhs) && same(other.rhs, line.rhs) {
        return fills;
    }
    was_just_written(w, inst)
}
