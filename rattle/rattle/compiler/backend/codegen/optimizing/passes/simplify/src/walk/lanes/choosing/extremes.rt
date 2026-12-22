// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A blend of two words by a comparison of the two: the lesser or the greater of each two lanes.

ghost { from Rattle.mid.types use LaneOp };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from Rattle.simplify.specs.Walk.Told.Units use Compared, Lesser, Orders, SameIf };

use crate::walk::lanes::choosing::masks::{AND, AND_NOT, defined, is_word};
use crate::walk::lanes::{Line, is_test};
use crate::walk::state::{Stage, Walk};
use machine::Width;
use mid::{BinOp, Cond, FloatCond, LaneOp, Operand};
use mid_func::lanes;
use mid_func::operand::same;
use support::word;

const OR: LaneOp = LaneOp::Each { op: BinOp::Or };

pub const XOR: LaneOp = LaneOp::Each { op: BinOp::Xor };

pub const GREATER: LaneOp = LaneOp::Test { cond: Cond::Sgt };

const LESS: LaneOp = LaneOp::FloatTest {
    cond: FloatCond::Lt,
};

/// A mask of the lanes where `above` is greater than `below`: the test `greater` of the two, or
/// `less` with them swapped.
#[derive(Clone, Copy)]
pub struct Order {
    pub w: Width,
    pub greater: Cond,
    pub less: Cond,
    pub above: Operand,
    pub below: Operand,
}

/// The word whose lanes had their top bits flipped.
pub fn unflipped(w: &Walk, width: Width, flipped: Operand) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) flipped }
    ensures { Compared w.now width flipped result }
{
    let Some(flip) = defined(w, flipped) else {
        return None;
    };
    let by = w.t.values.known_of(flip.rhs);
    if lanes::same(flip.op, XOR)
        && by.is_exact()
        && by.lo == lanes::units(width) << (word::bits(width) - 1)
    {
        Some(flip.lhs)
    } else {
        None
    }
}

fn tested(test: Line, greater: Cond, less: Cond) -> Order
    ensures {
        result ≡ record {
          w = test.w;
          greater = greater;
          less = less;
          above = test.lhs;
          below = test.rhs;
        }
    }
{
    Order {
        w: test.w,
        greater,
        less,
        above: test.lhs,
        below: test.rhs,
    }
}

/// The order that the mask tests. Bytes whose top bits were flipped go by their unsigned order.
fn order_of(w: &Walk, mask: Operand) -> Option<Order>
    requires { WalkOk w.now × Live (out_of w.now) mask }
    ensures { Orders w.now mask result }
{
    let Some(test) = defined(w, mask) else {
        return None;
    };
    if !lanes::same(test.op, GREATER) {
        return None;
    }
    if let Some(above) = unflipped(w, test.w, test.lhs) {
        if let Some(below) = unflipped(w, test.w, test.rhs) {
            return Some(Order {
                w: test.w,
                greater: Cond::Ugt,
                less: Cond::Ult,
                above,
                below,
            });
        }
    }
    Some(tested(test, Cond::Sgt, Cond::Slt))
}

fn choice(cond: Cond, w: Width, lhs: Operand, rhs: Operand) -> Line
    ensures { result ≡ record { op = LaneOp.Choose cond; w = w; lhs = lhs; rhs = rhs } }
{
    let op = LaneOp::Choose { cond };
    Line { op, w, lhs, rhs }
}

/// The choice of `kept` where the mask is set and of `rest` where it is not, if the mask says which
/// of the two floats is less.
fn of_floats(w: &Walk, mask: Operand, kept: Operand, rest: Operand) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) mask }
    ensures { Lesser w.now mask kept rest result }
{
    let Some(test) = defined(w, mask) else {
        return None;
    };
    let greater = !same(kept, test.lhs);
    let op = LaneOp::FloatChoose { greater };
    if !lanes::same(test.op, LESS) {
        return None;
    }
    let (less, more) = if greater { (rest, kept) } else { (kept, rest) };
    if !same(less, test.lhs) || !same(more, test.rhs) || !is_test(test.op, test.w) {
        return None;
    }
    Some(Line {
        op,
        w: test.w,
        lhs: kept,
        rhs: rest,
    })
}

/// `Or(m, AndNot(m, v))` where `m` tests all ones against `v`: a blend whose `And(m, ones)` has
/// folded to `m`. It is the choice of the greater, which `clamped` can read; for unsigned lanes
/// that is all ones, left as a choice so that the word stays like the words beside it.
fn of_ones(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    if !lanes::same(line.op, OR) {
        return None;
    }
    let rest = defined(w, line.rhs)?;
    if !lanes::same(rest.op, AND_NOT) || !same(rest.lhs, line.lhs) {
        return None;
    }
    let order = order_of(w, line.lhs)?;
    let cond = order.greater;
    if !lanes::has(&w.t.lanes, LaneOp::Choose { cond }, order.w) {
        return None;
    }
    if !same(rest.rhs, order.below) || !is_word(w, order.above, u64::MAX) {
        return None;
    }
    Some(choice(cond, order.w, order.above, order.below))
}

/// The choice that a blend makes of two words, by the mask's order.
pub fn chosen(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    if let Some(found) = of_ones(w, line) {
        return Some(found);
    }
    if let Some(found) = of_zero(w, line) {
        return Some(found);
    }
    blended(w, line)
}

/// A blend with 0, of which one half has folded away: the greater or the lesser of a lane and 0. It
/// waits for the last walk, since `packs` and `clamped` read the blend.
fn of_zero(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    if w.stage == Stage::Early {
        return None;
    }
    let keeps = lanes::same(line.op, AND);
    if !keeps && !lanes::same(line.op, AND_NOT) {
        return None;
    }
    let order = order_of(w, line.lhs)?;
    let (greater, less) = (order.greater, order.less);
    if !lanes::has(&w.t.lanes, LaneOp::Choose { cond: greater }, order.w) {
        return None;
    }
    if same(line.rhs, order.below) && is_word(w, order.above, 0) {
        let cond = if keeps { less } else { greater };
        return Some(choice(cond, order.w, order.below, order.above));
    }
    if same(line.rhs, order.above) && is_word(w, order.below, 0) {
        let cond = if keeps { greater } else { less };
        return Some(choice(cond, order.w, order.above, order.below));
    }
    None
}

fn blended(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    if !lanes::same(line.op, OR) {
        return None;
    }
    let Some(kept) = defined(w, line.lhs) else {
        return None;
    };
    let Some(rest) = defined(w, line.rhs) else {
        return None;
    };
    if !lanes::same(kept.op, AND) || !lanes::same(rest.op, AND_NOT) || !same(kept.lhs, rest.lhs) {
        return None;
    }
    if let Some(line) = of_floats(w, kept.lhs, kept.rhs, rest.rhs) {
        if lanes::has(&w.t.lanes, line.op, line.w) {
            return Some(line);
        }
    }
    let Some(order) = order_of(w, kept.lhs) else {
        return None;
    };
    let cond = order.greater;
    if !lanes::has(&w.t.lanes, LaneOp::Choose { cond }, order.w) {
        return None;
    }
    if same(kept.rhs, order.above) && same(rest.rhs, order.below) {
        return Some(choice(order.greater, order.w, kept.rhs, rest.rhs));
    }
    if same(kept.rhs, order.below) && same(rest.rhs, order.above) {
        return Some(choice(order.less, order.w, kept.rhs, rest.rhs));
    }
    None
}
