// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Products of lanes that were widened, as long products of the narrow lanes. The rules wait for
//! the last walk, since those of `products`, `dots` and `packs` read the wide lines.

ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost {
  from Rattle.simplify.specs.Walk.Told.Long use
    DefinedBy, Extended, HalfOf, Halved, MovedFrom, NarrowOf, long_op, narrow
};
ghost { from Rattle.simplify.specs.Walk.Told.Sides use Divided as Divided_ };
ghost { from Rattle.simplify.specs.Walk.Told.Units use SameIf, SameWord };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::lanes::choosing::masks::defined;
use crate::walk::lanes::divided::each_lane;
use crate::walk::lanes::{Line, beside, moved, numbered};
use crate::walk::state::{Dest, Stage, Walk};
use machine::Width;
use mid::{BinOp, LaneOp, Operand, Reg, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, reg, same};
use support::word;

const MUL: LaneOp = LaneOp::Each { op: BinOp::Mul };

/// The lanes of the low or the high half of `of`, which were extended to twice their width with
/// their signs.
#[derive(Clone, Copy)]
pub struct Narrow {
    pub of: Operand,
    pub high: bool,
}

impl Narrow {
    fn new(of: Operand, high: bool) -> Narrow
        ensures { result ≡ narrow of high }
    {
        Narrow { of, high }
    }
}

/// What the word was widened from, out of lanes of the width `half`.
fn narrow_of(w: &Walk, half: Width, a: Operand) -> Option<Narrow>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { NarrowOf w.now half a result }
{
    let line = defined(w, a)?;
    let LaneOp::Vector { op } = line.op else {
        return None;
    };
    if line.w != half {
        return None;
    }
    match op {
        VectorOp::ExtendLow => Some(Narrow::new(line.rhs, false)),
        VectorOp::ExtendHigh => Some(Narrow::new(line.rhs, true)),
        _ => None,
    }
}

fn long_op(x: Narrow) -> LaneOp
    ensures { result ≡ long_op x }
{
    let op = match x.high {
        false => VectorOp::MulLongLow,
        true => VectorOp::MulLongHigh,
    };
    LaneOp::Vector { op }
}

/// The width of the narrow lanes, if the line is a product in the last walk.
fn half_of(w: &Walk, line: Line) -> Option<Width>
    ensures { HalfOf line result }
{
    if w.stage != Stage::Last || !lanes::same(line.op, MUL) {
        return None;
    }
    match line.w {
        Width::W8 => None,
        Width::W16 => Some(Width::W8),
        Width::W32 => Some(Width::W16),
        Width::W64 => Some(Width::W32),
    }
}

/// A product of two words that were widened alike.
pub fn of_widened(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    let half = half_of(w, line)?;
    let x = narrow_of(w, half, line.lhs)?;
    let y = narrow_of(w, half, line.rhs)?;
    let op = long_op(x);
    if x.high != y.high || !lanes::has(&w.t.lanes, op, half) {
        return None;
    }
    Some(Line {
        op,
        w: half,
        lhs: x.of,
        rhs: y.of,
    })
}

const ADD: LaneOp = LaneOp::Each { op: BinOp::Add };

const WIDE: LaneOp = LaneOp::Vector {
    op: VectorOp::MulWide,
};

const UP: LaneOp = LaneOp::Vector { op: VectorOp::Shl };

const DOWN: LaneOp = LaneOp::Vector { op: VectorOp::Shr };

/// The line that wrote the word, if it does `op` at that width.
pub fn defined_by(w: &Walk, a: Operand, op: LaneOp, width: Width) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { DefinedBy w.now a op width result }
{
    let line = defined(w, a)?;
    if lanes::same(line.op, op) && line.w == width {
        Some(line)
    } else {
        None
    }
}

/// The word that a shift by 32 made `a` of.
pub fn moved_from(w: &Walk, a: Operand, op: LaneOp) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { MovedFrom w.now a op result }
{
    let line = defined_by(w, a, op, Width::W64)?;
    if same(line.rhs, imm(32)) {
        Some(line.lhs)
    } else {
        None
    }
}

fn same_pair(a: Operand, b: Operand, line: Line) -> bool
    ensures { T result → (a ≡ line.lhs) × (b ≡ line.rhs) }
{
    same(a, line.lhs) && same(b, line.rhs)
}

/// The product of two words, which lowering writes as three products of their halves where the
/// machine has none.
fn of_parts(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    if !lanes::same(line.op, ADD) {
        return None;
    }
    if line.w != Width::W64 {
        return None;
    }
    let low = defined_by(w, line.lhs, WIDE, Width::W32)?;
    let upper = moved_from(w, line.rhs, UP)?;
    let mixed = defined_by(w, upper, ADD, Width::W64)?;
    let one = defined_by(w, mixed.lhs, WIDE, Width::W32)?;
    let other = defined_by(w, mixed.rhs, WIDE, Width::W32)?;
    let a = moved_from(w, one.lhs, DOWN)?;
    let b = moved_from(w, other.rhs, DOWN)?;
    if !same_pair(a, one.rhs, low) {
        return None;
    }
    if !same_pair(other.lhs, b, low) {
        return None;
    }
    Some(Line {
        op: MUL,
        w: Width::W64,
        lhs: low.lhs,
        rhs: low.rhs,
    })
}

/// The same as `of_widened`, for a product in three parts.
pub fn of_widened_parts(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    let whole = of_parts(w, line)?;
    of_widened(w, whole)
}

/// A lane of the width `half`, at twice that width.
fn extended(half: Width, lane: u64) -> u64
    ensures { Extended half lane result }
{
    word::low(lanes::twice(half), word::sign_extend(half, lane))
}

/// The number that each lane of the word holds, cut to the width `half`, if extending it gives the
/// lane back.
fn halved(w: &Walk, half: Width, a: Operand) -> Option<u64>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { Halved w.now half a result }
{
    let lane = each_lane(w, lanes::twice(half), a)?;
    let low = word::low(half, lane);
    if extended(half, low) == lane {
        Some(low)
    } else {
        None
    }
}

/// A product of low halves as the product of the words, where both fit their low halves.
fn as_whole(w: &Walk, line: Line) -> Line
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameWord w.now line result × (result.lhs ≡ line.lhs) × (result.rhs ≡ line.rhs) }
{
    let (a, b) = (w.t.values.known_of(line.lhs), w.t.values.known_of(line.rhs));
    if lanes::same(line.op, WIDE) && a.fits(Width::W32) && b.fits(Width::W32) {
        Line {
            op: MUL,
            w: Width::W64,
            ..line
        }
    } else {
        line
    }
}

/// A product of a word that was widened and one number in each lane.
pub fn by_number(w: &mut Walk, dst: Reg, line: Line) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) line.lhs
        × Live (out_of w.old) line.rhs
    }
    ensures { Divided_ w.old w.new dst line result }
{
    let whole = as_whole(w, line);
    let half = half_of(w, whole)?;
    let x = narrow_of(w, half, line.lhs)?;
    let number = halved(w, half, line.rhs)?;
    let op = long_op(x);
    if !lanes::has(&w.t.lanes, op, half) || !beside::counts_alike(w, dst, line) {
        return None;
    }
    let all = imm(word::mul(number, lanes::units(half)));
    let made = Line {
        op,
        w: half,
        lhs: x.of,
        rhs: reg(moved(w, Dest::Fresh, all)),
    };
    Some(numbered(w, Dest::Reg { reg: dst }, made))
}
