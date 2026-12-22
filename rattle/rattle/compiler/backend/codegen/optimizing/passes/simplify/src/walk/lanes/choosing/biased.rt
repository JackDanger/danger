// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rules for a flip of the top bits of a sum, and for a lane tested against two numbers.

ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from Rattle.simplify.specs.Walk.Told.Ranges use Bounded, RangeOf, SumLine };
ghost { from Rattle.simplify.specs.Walk.Told.Tops use Weighed };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from RattleLemmas.Widths use sign_place as hbits };

use crate::walk::lanes::choosing::extremes::{GREATER, XOR};
use crate::walk::lanes::choosing::masks::{AND, defined};
use crate::walk::lanes::divided::each_lane;
use crate::walk::lanes::sides::{number, step, with_mate};
use crate::walk::lanes::{Line, beside, moved};
use crate::walk::state::{Dest, Stage, Walk};
use machine::Width;
use mid::{BinOp, Cond, LaneOp, Operand, Reg};
use mid_func::lanes;
use mid_func::operand::{imm, reg, same};
use support::word;

const ADD: LaneOp = LaneOp::Each { op: BinOp::Add };

const SUB: LaneOp = LaneOp::Each { op: BinOp::Sub };

const AT_LEAST: LaneOp = LaneOp::Test { cond: Cond::Uge };

fn is_sum(op: LaneOp) -> bool
    ensures { T result → SumLine op }
{
    if lanes::same(op, ADD) {
        return true;
    }
    if lanes::same(op, SUB) {
        return true;
    }
    false
}

/// To flip the top bit of a lane is to add that bit, so a flip goes into the word that a sum adds:
/// `(x - a) ^ top` is `x - (a ^ top)`. It waits for the last walk, since `extremes` reads flips.
fn flipped_sum(w: &mut Walk, line: Line) -> Option<Line>
    requires { WalkOk w.old × Live (out_of w.old) line.lhs × Live (out_of w.old) line.rhs }
    ensures { Weighed w.old w.new line result }
{
    if w.stage == Stage::Early || !lanes::same(line.op, XOR) {
        return None;
    }
    let sum = defined(w, line.lhs)?;
    if !is_sum(sum.op) {
        return None;
    }
    let by = w.t.values.known_of(line.rhs);
    let added = w.t.values.known_of(sum.rhs);
    let top = lanes::units(sum.w) << (word::bits(sum.w) - 1);
    if !by.is_exact() || by.lo != top || !added.is_exact() {
        return None;
    }
    let rhs = reg(moved(w, Dest::Fresh, imm(added.lo ^ top)));
    Some(Line {
        op: sum.op,
        w: sum.w,
        lhs: sum.lhs,
        rhs,
    })
}

/// In each lane `x` is at least `least` and at most `most`.
#[derive(Clone, Copy)]
struct Range {
    x: Operand,
    w: Width,
    least: u64,
    most: u64,
}

/// The range that two tests by `AT_LEAST` give, the first of a least value and the second of a
/// most.
fn between(w: &Walk, lower: Line, upper: Line) -> Option<Range>
    requires {
        WalkOk w.now
        × Live (out_of w.now) lower.lhs
        × Live (out_of w.now) lower.rhs
        × Live (out_of w.now) upper.lhs
        × Live (out_of w.now) upper.rhs
    }
    ensures { Bounded w.now lower upper result }
{
    if !same(lower.lhs, upper.rhs) || lower.w != upper.w {
        return None;
    }
    let least = each_lane(w, lower.w, lower.rhs)?;
    let most = each_lane(w, lower.w, upper.lhs)?;
    if least >= most || most - least == word::mask(lower.w) {
        return None;
    }
    Some(Range {
        x: lower.lhs,
        w: lower.w,
        least,
        most,
    })
}

/// The range that an `And` of two tests asks for.
fn range_of(w: &Walk, line: Line) -> Option<Range>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { RangeOf w.now line result }
{
    if !lanes::same(line.op, AND) {
        return None;
    }
    let a = defined(w, line.lhs)?;
    let b = defined(w, line.rhs)?;
    if !lanes::same(a.op, AT_LEAST) || !lanes::same(b.op, AT_LEAST) {
        return None;
    }
    match between(w, a, b) {
        Some(found) => Some(found),
        None => between(w, b, a),
    }
}

/// The word that the mate of the line tests, if it asks for the same range: the two words of a
/// register change together. No answer needs to be right.
fn mate_of(w: &Walk, dst: Reg, r: Range) -> Option<Operand>
    requires { WalkOk w.now }
{
    let Some(other) = beside::mate(w, dst) else {
        return Some(r.x);
    };
    let found = range_of(w, other)?;
    if found.w == r.w && found.least == r.least && found.most == r.most {
        Some(found.x)
    } else {
        None
    }
}

/// The top bit of a lane.
fn lane_top(w: Width) -> u64
    ensures { result ≡ 2 ^ hbits (width w) }
{
    match w {
        Width::W8 => 0x80,
        Width::W16 => 0x8000,
        Width::W32 => 0x8000_0000,
        Width::W64 => 0x8000_0000_0000_0000,
    }
}

/// `least <= x <= most` is one signed test: `(x - least) ^ top` is less than
/// `(most - least + 1) ^ top`. Where `least` is the top bit the difference takes no line, and the
/// rule saves none. It waits for the last walk, since `extremes` and `clamped` read tests.
fn ranged(w: &mut Walk, dst: Reg, line: Line) -> Option<Line>
    requires { WalkOk w.old × Live (out_of w.old) line.lhs × Live (out_of w.old) line.rhs }
    ensures { Weighed w.old w.new line result }
{
    if w.stage == Stage::Early {
        return None;
    }
    let r = range_of(w, line)?;
    let top = lane_top(r.w);
    if !lanes::has(&w.t.lanes, GREATER, r.w)
        || !lanes::has(&w.t.lanes, SUB, r.w)
        || r.least == top
    {
        return None;
    }
    let mate = mate_of(w, dst, r)?;
    let units = lanes::units(r.w);
    let asked = with_mate(w, r.x, mate);
    let from = number(w, word::mul(r.least ^ top, units));
    let diff = step(w, SUB, r.w, asked, from);
    let count = word::mul((r.most - r.least + 1) ^ top, units);
    let lhs = reg(moved(w, Dest::Fresh, imm(count)));
    Some(Line {
        op: GREATER,
        w: r.w,
        lhs,
        rhs: diff.own,
    })
}

/// The line that stands for the given one by either rule.
pub fn rewritten(w: &mut Walk, dst: Reg, line: Line) -> Option<Line>
    requires { WalkOk w.old × Live (out_of w.old) line.lhs × Live (out_of w.old) line.rhs }
    ensures { Weighed w.old w.new line result }
{
    if let Some(other) = flipped_sum(w, line) {
        return Some(other);
    }
    ranged(w, dst, line)
}
