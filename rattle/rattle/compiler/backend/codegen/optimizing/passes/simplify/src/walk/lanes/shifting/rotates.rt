// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rotates, written as two shifts and an or.

ghost { from Rattle.mid.types use Operand };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost {
  from Rattle.simplify.specs.Walk.Told.Rotates use
    BytesMoved, IsTurn, LookedUp, MovedBy, MovedOf, Sources, Through, TurnedBytes, Turns,
    either_line, look_line
};
ghost { from Rattle.simplify.specs.Walk.Told.Sides use LineOf };
ghost { from Rattle.simplify.specs.Walk.Told.Units use SameIf, SameWord };
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };

use crate::walk::lanes::choosing::masks::{defined, is_word};
use crate::walk::lanes::sides::Sides;
use crate::walk::lanes::widths::long::defined_by;
use crate::walk::lanes::{Line, beside, moved, numbered};
use crate::walk::state::{Dest, Walk};
use machine::Width;
use mid::{BinOp, LaneOp, Operand, Reg, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, reg, same};
use support::word;

const LEFT: LaneOp = LaneOp::Vector { op: VectorOp::Shl };

const RIGHT: LaneOp = LaneOp::Vector { op: VectorOp::Shr };

const ROTATE: LaneOp = LaneOp::Vector { op: VectorOp::Rol };

/// The rotate of which these are the shift left and the shift right.
fn of_shifts(up: Line, down: Line) -> Option<Line>
    ensures { Turns up down result }
{
    if !lanes::same(up.op, LEFT) || !lanes::same(down.op, RIGHT) {
        return None;
    }
    if up.w != down.w || !same(up.lhs, down.lhs) {
        return None;
    }
    let Operand::Imm { bits: count } = up.rhs else {
        return None;
    };
    let Operand::Imm { bits: rest } = down.rhs else {
        return None;
    };
    let whole = word::bits(up.w) as u64;
    if count == 0 || count >= whole || rest != whole - count {
        return None;
    }
    Some(Line {
        op: ROTATE,
        w: up.w,
        lhs: up.lhs,
        rhs: imm(count),
    })
}

/// The rotate that an or of two shifts gives, in either order.
fn of_or(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result × IsTurn result }
{
    let is_or = lanes::same(line.op, LaneOp::Each { op: BinOp::Or });
    if !is_or {
        return None;
    }
    let Some(first) = defined(w, line.lhs) else {
        return None;
    };
    let Some(second) = defined(w, line.rhs) else {
        return None;
    };
    if let Some(found) = of_shifts(first, second) {
        return Some(found);
    }
    of_shifts(second, first)
}

/// For each byte of a word whose lanes turn left by `bytes` bytes, the byte that it comes from.
fn sources(width: Width, bytes: u64) -> u64
    requires { bytes < 8 }
    ensures { Sources width bytes result }
{
    let per = word::bytes(width) as u64;
    let mut all = 0;
    for j in 0..8 {
        let from = j / per * per + (j + 8 - bytes) % per;
        all |= from << (8 * j);
    }
    all
}

fn look(w: &mut Walk, high: bool, table: Operand, at: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) table × Live (out_of w.old) at }
    ensures { LineOf w.old w.new Dest.Fresh (look_line high table at) result }
{
    let line = Line {
        op: LaneOp::Lookup { high },
        w: Width::W8,
        lhs: table,
        rhs: at,
    };
    numbered(w, Dest::Fresh, line)
}

fn either(w: &mut Walk, lhs: Operand, rhs: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) lhs × Live (out_of w.old) rhs }
    ensures { LineOf w.old w.new Dest.Fresh (either_line lhs rhs) result }
{
    let op = LaneOp::Each { op: BinOp::Or };
    let width = Width::W64;
    numbered(
        w,
        Dest::Fresh,
        Line {
            op,
            w: width,
            lhs,
            rhs,
        },
    )
}

/// Both words of a table with their bytes moved as `from` says, in the lines that selection joins.
fn moved_bytes(w: &mut Walk, low: Operand, high: Operand, from: u64) -> Sides
    requires { WalkOk w.old × Live (out_of w.old) low × Live (out_of w.old) high }
    ensures { BytesMoved w.old w.new low high from result }
{
    let below = reg(moved(w, Dest::Fresh, imm(from)));
    let above = reg(moved(w, Dest::Fresh, imm(from | 0x0808_0808_0808_0808)));
    looked_up(w, low, high, below, above)
}

/// The bytes of the table of `low` and `high` that two words name.
fn looked_up(w: &mut Walk, low: Operand, high: Operand, below: Operand, above: Operand) -> Sides
    requires {
        WalkOk w.old
        × Live (out_of w.old) low
        × Live (out_of w.old) high
        × Live (out_of w.old) below
        × Live (out_of w.old) above
    }
    ensures { LookedUp w.old w.new low high below above result }
{
    let a = look(w, false, low, below);
    let b = look(w, true, high, above);
    let c = look(w, true, high, below);
    let d = look(w, false, low, above);
    let own = either(w, a, c);
    let mate = either(w, b, d);
    Sides { own, mate }
}

/// A word whose byte `j` is the byte of `word` that byte `j` of `from` names.
#[derive(Clone, Copy)]
pub struct Moved {
    pub word: Operand,
    pub from: u64,
}

const IN_HIGH: u64 = 0x0808_0808_0808_0808;

const PLACES: u64 = 0x0707_0707_0707_0707;

const LOW: LaneOp = LaneOp::Lookup { high: false };

const HIGH: LaneOp = LaneOp::Lookup { high: true };

/// What two look-ups at the same places find, if all the places lie in one word of the table.
fn moved_by(w: &Walk, low: Line, high: Line) -> Option<Moved>
    requires { WalkOk w.now × Live (out_of w.now) low.rhs }
    ensures { MovedBy w.now low high result }
{
    if !same(low.rhs, high.rhs) {
        return None;
    }
    let from = w.t.values.known_of(low.rhs).lo & PLACES;
    if is_word(w, low.rhs, from) {
        let word = low.lhs;
        return Some(Moved { word, from });
    }
    if is_word(w, low.rhs, from | IN_HIGH) {
        let word = high.lhs;
        return Some(Moved { word, from });
    }
    None
}

fn moved_of(w: &Walk, a: Operand) -> Option<Moved>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { MovedOf w.now a result }
{
    let or = defined_by(w, a, LaneOp::Each { op: BinOp::Or }, Width::W64)?;
    if let Some(low) = defined_by(w, or.lhs, LOW, Width::W8) {
        let high = defined_by(w, or.rhs, HIGH, Width::W8)?;
        return moved_by(w, low, high);
    }
    let above = defined_by(w, or.lhs, HIGH, Width::W8)?;
    let below = defined_by(w, or.rhs, LOW, Width::W8)?;
    moved_by(w, below, above)
}

/// The places of a move by `first` and then by `then`.
fn through(first: u64, then: u64) -> u64
    ensures { Through first then result }
{
    let mut all = 0;
    for j in 0..8u64 {
        let from = (first >> (8 * ((then >> (8 * j)) % 8))) % 256;
        all |= from << (8 * j);
    }
    all
}

/// The rotate of a word whose bytes were moved before, as one look-up. `beside` is the mate's word.
fn again(
    w: &mut Walk,
    dst: Reg,
    line: Line,
    found: Line,
    beside: Operand,
    bits: u64,
) -> Option<Operand>
    requires {
        WalkOk w.old
        × SameWord w.old line found
        × IsTurn (Option.some found)
        × (found.rhs ≡ Operand.Imm bits)
        × (bits % 8 ≡ 0)
        × (bits < 64)
        × Live (out_of w.old) beside
    }
    ensures { TurnedBytes w.old w.new dst line result }
{
    let own = moved_of(w, found.lhs)?;
    let mate = moved_of(w, beside)?;
    let is_held = w.t.table.holds(&w.analyses.dom, mate.word, w.block);
    if !is_held || mate.from != own.from || same(mate.word, own.word) {
        return None;
    }
    let from = through(own.from, sources(found.w, bits / 8));
    if beside::comes_second(w, dst) {
        Some(moved_bytes(w, mate.word, own.word, from).mate)
    } else {
        Some(moved_bytes(w, own.word, mate.word, from).own)
    }
}

/// Whether the machine has such look-ups.
fn has_lookup(w: &Walk) -> bool {
    let high = false;
    lanes::has(&w.t.lanes, LaneOp::Lookup { high }, Width::W8)
}

/// A rotate by whole bytes as a look-up in the two words of a register, where the machine has
/// look-ups.
pub fn by_bytes(w: &mut Walk, dst: Reg, line: Line) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) line.lhs
        × Live (out_of w.old) line.rhs
    }
    ensures { TurnedBytes w.old w.new dst line result }
{
    let found = of_or(w, line)?;
    if !has_lookup(w) {
        return None;
    }
    let other = beside::mate(w, dst)?;
    let turned = of_or(w, other)?;
    let Operand::Imm { bits } = found.rhs else {
        return None;
    };
    if turned.w != found.w || !same(turned.rhs, found.rhs) || bits % 8 != 0 || bits >= 64 {
        return None;
    }
    if !w.t.table.holds(&w.analyses.dom, turned.lhs, w.block) || same(turned.lhs, found.lhs) {
        return None;
    }
    if let Some(once) = again(w, dst, line, found, turned.lhs, bits) {
        return Some(once);
    }
    let from = sources(found.w, bits / 8);
    if beside::comes_second(w, dst) {
        Some(moved_bytes(w, turned.lhs, found.lhs, from).mate)
    } else {
        Some(moved_bytes(w, found.lhs, turned.lhs, from).own)
    }
}
