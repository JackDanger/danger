// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sums and differences that are held to the range of their width, and magnitudes.

ghost { from Rattle.mid.types use BinOp, Cond, LaneOp };
ghost { from Rattle.simplify.specs.Variants use a_binop_or };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost {
  from Rattle.simplify.specs.Walk.Told.Clamps use
    Beside, BlendOf, Complement, IsEnd, Made, MadeAt, Offered, XorOf
};
ghost { from Rattle.simplify.specs.Walk.Told.Units use SameIf };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::lanes::Line;
use crate::walk::lanes::choosing::masks::{AND, defined, is_word};
use crate::walk::state::Walk;
use machine::Width;
use mid::{BinOp, Cond, LaneOp, Operand, VectorOp};
use mid_func::lanes;
use mid_func::operand::{same, same_pair};
use support::word;

const ADD: LaneOp = LaneOp::Each { op: BinOp::Add };

const SUB: LaneOp = LaneOp::Each { op: BinOp::Sub };

const OR: LaneOp = LaneOp::Each { op: BinOp::Or };

const XOR: LaneOp = LaneOp::Each { op: BinOp::Xor };

const AND_NOT: LaneOp = LaneOp::Vector {
    op: VectorOp::AndNot,
};

/// The line of this operation that wrote the word.
fn made_by(w: &Walk, op: LaneOp, word: Operand) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) word }
    ensures { Made w.now op word result }
{
    let line = defined(w, word)?;
    if lanes::same(line.op, op) {
        Some(line)
    } else {
        None
    }
}

/// The same, at this width.
pub fn made_at(w: &Walk, op: LaneOp, width: Width, word: Operand) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) word }
    ensures { MadeAt w.now op width word result }
{
    let line = made_by(w, op, word)?;
    if line.w == width { Some(line) } else { None }
}

fn if_has(w: &Walk, op: VectorOp, width: Width, lhs: Operand, rhs: Operand) -> Option<Line>
    requires { WalkOk w.now }
    ensures { Offered op width lhs rhs result }
{
    let op = LaneOp::Vector { op };
    if lanes::has(&w.t.lanes, op, width) {
        Some(Line {
            op,
            w: width,
            lhs,
            rhs,
        })
    } else {
        None
    }
}

/// The operand of the line beside `a`.
fn beside(line: Line, a: Operand) -> Option<Operand>
    ensures { Beside line a result }
{
    if same(line.lhs, a) {
        Some(line.rhs)
    } else if same(line.rhs, a) {
        Some(line.lhs)
    } else {
        None
    }
}

fn is_complement(w: &Walk, x: Operand, a: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) x }
    ensures { T result → Complement w.now x a }
{
    match made_by(w, XOR, x) {
        Some(flip) => same(flip.lhs, a) && is_word(w, flip.rhs, u64::MAX),
        None => false,
    }
}

/// `a + min(b, !a)`
fn sum(w: &Walk, width: Width, a: Operand, added: Operand) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) a × Live (out_of w.now) added }
    ensures {
        SameIf w.now (record { op = LaneOp.Each BinOp.Add; w = width; lhs = a; rhs = added }) result
    }
{
    let least = made_at(w, LaneOp::Choose { cond: Cond::Ult }, width, added)?;
    if is_complement(w, least.rhs, a) {
        return if_has(w, VectorOp::AddClamped, width, a, least.lhs);
    }
    if is_complement(w, least.lhs, a) {
        return if_has(w, VectorOp::AddClamped, width, a, least.rhs);
    }
    None
}

/// `max(a, b) - b`
fn difference(w: &Walk, line: Line) -> Option<Line>
    requires {
        WalkOk w.now
        × Live (out_of w.now) line.lhs
        × Live (out_of w.now) line.rhs
        × (line.op ≡ LaneOp.Each BinOp.Sub)
    }
    ensures { SameIf w.now line result }
{
    let most = made_at(w, LaneOp::Choose { cond: Cond::Ugt }, line.w, line.lhs)?;
    let a = beside(most, line.rhs)?;
    if_has(w, VectorOp::SubClamped, line.w, a, line.rhs)
}

/// `max(0 - a, a)`
fn magnitude(w: &Walk, line: Line) -> Option<Line>
    requires {
        WalkOk w.now
        × Live (out_of w.now) line.lhs
        × Live (out_of w.now) line.rhs
        × (line.op ≡ LaneOp.Choose Cond.Sgt)
    }
    ensures { SameIf w.now line result }
{
    let negated = made_at(w, SUB, line.w, line.lhs)?;
    if is_word(w, negated.lhs, 0) && same(negated.rhs, line.rhs) {
        return if_has(w, VectorOp::Magnitude, line.w, line.rhs, line.rhs);
    }
    None
}

/// `kept` where the lanes of `on` are negative, and else `rest`.
#[derive(Clone, Copy)]
struct Blend {
    w: Width,
    on: Operand,
    kept: Operand,
    rest: Operand,
}

fn blend_of(w: &Walk, line: Line) -> Option<Blend>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { BlendOf w.now line result }
{
    let kept = made_by(w, AND, line.lhs)?;
    let rest = made_by(w, AND_NOT, line.rhs)?;
    let test = made_by(w, LaneOp::Test { cond: Cond::Sgt }, kept.lhs)?;
    if same(kept.lhs, rest.lhs) && is_word(w, test.lhs, 0) {
        Some(Blend {
            w: test.w,
            on: test.rhs,
            kept: kept.rhs,
            rest: rest.rhs,
        })
    } else {
        None
    }
}

/// Whether the word is the end of the signed range on the side of each lane of `a`.
fn is_end(w: &Walk, width: Width, end: Operand, a: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) end }
    ensures { T result → IsEnd w.now width end a }
{
    let Some(line) = made_by(w, OR, end) else {
        return false;
    };
    let Some(ends) = blend_of(w, line) else {
        return false;
    };
    let least = lanes::units(width) << (word::bits(width) - 1);
    ends.w == width
        && same(ends.on, a)
        && is_word(w, ends.kept, least)
        && is_word(w, ends.rest, !least)
}

fn is_xor_of(w: &Walk, x: Operand, a: Operand, b: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) x }
    ensures { T result → XorOf w.now x a b }
{
    match made_by(w, XOR, x) {
        Some(line) => same_pair(line.lhs, line.rhs, a, b),
        None => false,
    }
}

/// The end of the range where the wrapped result has a sign that it should not have.
fn signed(w: &Walk, line: Line) -> Option<Line>
    requires {
        WalkOk w.now
        × Live (out_of w.now) line.lhs
        × Live (out_of w.now) line.rhs
        × (line.op ≡ LaneOp.Each a_binop_or)
    }
    ensures { SameIf w.now line result }
{
    let blend = blend_of(w, line)?;
    let wrapped = defined(w, blend.rest)?;
    let wrong = made_by(w, AND, blend.on)?;
    let (a, b) = (wrapped.lhs, wrapped.rhs);
    if wrapped.w != blend.w || !is_end(w, blend.w, blend.kept, a) {
        return None;
    }
    if lanes::same(wrapped.op, ADD)
        && is_xor_of(w, wrong.lhs, a, blend.rest)
        && is_xor_of(w, wrong.rhs, b, blend.rest)
    {
        return if_has(w, VectorOp::AddClampedSigned, blend.w, a, b);
    }
    if lanes::same(wrapped.op, SUB)
        && is_xor_of(w, wrong.lhs, a, b)
        && is_xor_of(w, wrong.rhs, a, blend.rest)
    {
        return if_has(w, VectorOp::SubClampedSigned, blend.w, a, b);
    }
    None
}

pub fn clamped(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    match line.op {
        LaneOp::Each { op: BinOp::Add } => sum(w, line.w, line.lhs, line.rhs),
        LaneOp::Each { op: BinOp::Sub } => difference(w, line),
        LaneOp::Each { op: BinOp::Or } => signed(w, line),
        LaneOp::Choose { cond: Cond::Sgt } => magnitude(w, line),
        _ => None,
    }
}
