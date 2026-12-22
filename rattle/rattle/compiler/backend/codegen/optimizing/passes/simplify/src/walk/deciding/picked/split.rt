// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A test that holds where either of two does, and what is left of it where one of the two is
//! known.

ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from Rattle.simplify.specs.Walk.Told.Blends use EitherOf, ReadsAs, SaysAt, TestOf };

use crate::values::known::Truth;
use crate::walk::deciding::gaps;
use crate::walk::state::Walk;
use crate::walk::tables::values::def;
use mid::{BinOp, Cond, Inst, Operand, Test};
use mid_func::operand::{imm, same};

#[derive(Clone, Copy)]
pub struct Either {
    pub first: Test,
    pub second: Test,
}

/// The test whose outcome the flag holds.
fn test_of(w: &Walk, flag: Operand) -> Option<Test>
    requires { WalkOk w.now × Live (out_of w.now) flag }
    ensures { TestOf w.now flag result }
{
    let Inst::Set { test, .. } = def(w.out, &w.t.values, flag) else {
        return None;
    };
    Some(test)
}

/// This test holds where either of the two does.
pub fn either_of(w: &Walk, test: Test) -> Option<Either>
    requires { WalkOk w.now × LiveTest (out_of w.now) test }
    ensures { EitherOf w.now test result }
{
    let Test::Int {
        cond: Cond::Ne,
        lhs: flag,
        rhs: zero,
        ..
    } = test
    else {
        return None;
    };
    let Inst::Bin { op, lhs, rhs, .. } = def(w.out, &w.t.values, flag) else {
        return None;
    };
    let BinOp::Or = op else {
        return None;
    };
    if !same(zero, imm(0)) {
        return None;
    }
    let first = test_of(w, lhs)?;
    let second = test_of(w, rhs)?;
    Some(Either { first, second })
}

fn outcome(w: &Walk, test: Test) -> Truth
    requires { WalkOk w.now × LiveTest (out_of w.now) test }
    ensures { SaysAt w.now test result }
{
    gaps::decide(w.out, w.t, &w.analyses.dom, w.block, test)
}

/// What is known of the test, which holds too where one of two that it joins does.
pub fn decide(w: &Walk, test: Test) -> Truth
    requires { WalkOk w.now × LiveTest (out_of w.now) test }
    ensures { SaysAt w.now test result }
{
    if let Some(tests) = either_of(w, test) {
        if let Truth::Holds = outcome(w, tests.first) {
            return Truth::Holds;
        }
        if let Truth::Holds = outcome(w, tests.second) {
            return Truth::Holds;
        }
    }
    outcome(w, test)
}

/// The one test of two that is left where the other fails.
pub fn left_of(w: &Walk, test: Test) -> Test
    requires { WalkOk w.now × LiveTest (out_of w.now) test }
    ensures { ReadsAs w.now test result }
{
    let Some(tests) = either_of(w, test) else {
        return test;
    };
    if let Truth::Fails = outcome(w, tests.first) {
        return tests.second;
    }
    if let Truth::Fails = outcome(w, tests.second) {
        return tests.first;
    }
    test
}
