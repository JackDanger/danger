// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A test of integers as a line on lanes. Lanes have tests for equality and for the signed order.

ghost { from Rattle.lanes_theory.specs.Lane use Floating };
ghost { from Rattle.mid.types use LaneOp };
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from Rattle.simplify.specs.Walk.Told.Blends use IsSmall, NumberLine, Opposed };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::values::eval;
use crate::walk::lanes::Line;
use crate::walk::state::Walk;
use crate::walk::words::negated::top_of;
use machine::{Size, Width};
use mid::{Cond, LaneOp, Operand, Test};
use mid_func::lanes::has;
use mid_func::operand::{imm, same};
use support::word;

fn line(cond: Cond, w: Width, lhs: Operand, rhs: Operand) -> Line
    ensures { result ≡ record { op = LaneOp.Test cond; w = w; lhs = lhs; rhs = rhs } }
{
    let op = LaneOp::Test { cond };
    Line { op, w, lhs, rhs }
}

/// Whether the operand fits the width, and is not negative as a whole word.
fn is_small(w: &Walk, width: Width, a: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { T result → IsSmall w.now width a }
{
    let k = w.t.values.known_of(a);
    if !k.fits(width) {
        return false;
    }
    k.hi < 0x8000_0000_0000_0000
}

/// The test on whole words, which masks a float of either size.
fn on_words(w: &Walk, test: Test) -> Option<Line>
    requires { WalkOk w.now × LiveTest (out_of w.now) test }
    ensures { NumberLine w.now test result }
{
    let Test::Int {
        cond,
        w: width,
        lhs,
        rhs,
    } = test
    else {
        return None;
    };
    if !is_small(w, width, lhs) {
        return None;
    }
    if !is_small(w, width, rhs) {
        return None;
    }
    match cond {
        Cond::Eq => Some(line(Cond::Eq, Width::W64, lhs, rhs)),
        Cond::Ugt => Some(line(Cond::Sgt, Width::W64, lhs, rhs)),
        Cond::Ult => Some(line(Cond::Sgt, Width::W64, rhs, lhs)),
        _ => None,
    }
}

fn is_floating(width: Width) -> bool
    ensures { T result → Floating width }
{
    match width {
        Width::W32 => true,
        Width::W64 => true,
        _ => false,
    }
}

/// The test at its own width.
fn as_it_is(w: &Walk, test: Test) -> Option<Line>
    requires { WalkOk w.now × LiveTest (out_of w.now) test }
    ensures { NumberLine w.now test result }
{
    let Test::Int {
        cond,
        w: width,
        lhs,
        rhs,
    } = test
    else {
        return None;
    };
    if !is_floating(width) {
        return None;
    }
    match cond {
        Cond::Eq => Some(line(Cond::Eq, width, lhs, rhs)),
        Cond::Sgt => Some(line(Cond::Sgt, width, lhs, rhs)),
        Cond::Slt => Some(line(Cond::Sgt, width, rhs, lhs)),
        _ => None,
    }
}

/// The test for a negative number, where the test asks if its top bit is other than 0.
fn by_sign(w: &Walk, s: Size, test: Test) -> Option<Line>
    requires { WalkOk w.now × LiveTest (out_of w.now) test }
    ensures { NumberLine w.now test result }
{
    let Test::Int { cond, lhs, rhs, .. } = test else {
        return None;
    };
    let Cond::Ne = cond else {
        return None;
    };
    if !same(rhs, imm(0)) {
        return None;
    }
    let number = top_of(w.out, &w.t.values, s, lhs)?;
    Some(line(Cond::Sgt, word::width_of(s), rhs, number))
}

/// Whether `by_sign` is to take the opposite test.
fn asks_sign(w: &Walk, test: Test) -> bool
    requires { WalkOk w.now × LiveTest (out_of w.now) test }
{
    let Test::Int { lhs, rhs, .. } = test else {
        return false;
    };
    same(rhs, imm(0))
        && (top_of(w.out, &w.t.values, Size::S64, lhs).is_some()
            || top_of(w.out, &w.t.values, Size::S32, lhs).is_some())
}

fn any_line(w: &Walk, test: Test) -> Option<Line>
    requires { WalkOk w.now × LiveTest (out_of w.now) test }
    ensures { NumberLine w.now test result }
{
    if let Some(found) = by_sign(w, Size::S64, test) {
        return Some(found);
    }
    if let Some(found) = by_sign(w, Size::S32, test) {
        return Some(found);
    }
    if asks_sign(w, test) {
        return None;
    }
    match on_words(w, test) {
        Some(found) => Some(found),
        None => as_it_is(w, test),
    }
}

/// The line whose lowest lane is all ones where the test holds, and else 0.
pub fn line_of(w: &Walk, test: Test) -> Option<Line>
    requires { WalkOk w.now × LiveTest (out_of w.now) test }
    ensures { NumberLine w.now test result }
{
    let found = any_line(w, test)?;
    if has(&w.t.lanes, found.op, found.w) {
        Some(found)
    } else {
        None
    }
}

/// The test of the same integers that holds where this one fails.
pub fn opposite_of(test: Test) -> Option<Test>
    ensures { Opposed test result }
{
    let Test::Int { cond, w, lhs, rhs } = test else {
        return None;
    };
    let cond = eval::negated(cond);
    Some(Test::Int { cond, w, lhs, rhs })
}
