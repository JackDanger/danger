// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A select with another on one side, of the same operands, that may give what the other side
//! gives. One test says where the two pick something else.

ghost { from Rattle.simplify.specs.Rules.Nested use AsWay, BothAs };
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from Rattle.simplify.specs.Walk.Told.Blends use PicksAs };

use crate::walk::deciding::conditions::unextended;
use crate::walk::deciding::picked::numbers;
use crate::walk::deciding::picked::numbers::{Choice, are_alike};
use crate::walk::deciding::ways::{Way, is_equality};
use crate::walk::state::Walk;
use crate::walk::tables::values::def;
use mid::{Inst, Operand, Test};
use mid_func::operand::same;

/// Where the test has the outcome.
fn way_of(test: Test, outcome: bool) -> Way
    ensures { AsWay test outcome result }
{
    if outcome {
        Way::When { test }
    } else {
        Way::When { test }.not()
    }
}

/// The test that holds where each of the two has its outcome.
pub fn both(first: Test, outcome: bool, second: Test, inner: bool) -> Option<Test>
    ensures { BothAs first outcome second inner result }
{
    match way_of(first, outcome).and(way_of(second, inner)) {
        Way::When { test } => Some(test),
        _ => None,
    }
}

/// The select gives `nested` where the test has the outcome, and else `kept`.
fn under(w: &Walk, test: Test, outcome: bool, nested: Operand, kept: Operand) -> Option<Choice>
    requires {
        WalkOk w.now
        × LiveTest (out_of w.now) test
        × Live (out_of w.now) nested
        × Live (out_of w.now) kept
    }
    ensures { PicksAs w.now test (cond outcome nested kept) (cond outcome kept nested) result }
{
    let Inst::Select {
        test: second,
        yes,
        no,
        ..
    } = def(w.out, &w.t.values, nested)
    else {
        return None;
    };
    if are_alike(w.out, &w.t.values, no, kept) {
        let test = both(test, outcome, second, true)?;
        return Some(Choice {
            test,
            yes,
            no: kept,
        });
    }
    if are_alike(w.out, &w.t.values, yes, kept) {
        let test = both(test, outcome, second, false)?;
        return Some(Choice {
            test,
            yes: no,
            no: kept,
        });
    }
    None
}

/// With `turned`, `no` is the test's left side.
fn on_sides(w: &Walk, test: Test, yes: Operand, no: Operand, turned: bool) -> Option<Choice>
    requires { WalkOk w.now × Live (out_of w.now) yes × Live (out_of w.now) no }
    ensures { PicksAs w.now test yes no result }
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
    // A test for a tie waits to be joined with the order above it.
    if is_equality(cond) {
        return None;
    }
    let left = if turned { no } else { yes };
    let right = if turned { yes } else { no };
    let a = unextended(w.out, &w.t.values, width, left);
    let b = unextended(w.out, &w.t.values, width, right);
    if !same(lhs, a) || !same(rhs, b) {
        return None;
    }
    let test = Test::Int {
        cond,
        w: width,
        lhs: left,
        rhs: right,
    };
    Some(Choice { test, yes, no })
}

/// The test on what the select picks, where it compares what those two extend. `vector` and
/// selection then see the lesser or the greater.
pub fn of_sides(w: &Walk, test: Test, yes: Operand, no: Operand) -> Option<Choice>
    requires {
        WalkOk w.now
        × Live (out_of w.now) yes
        × Live (out_of w.now) no
        × LiveTest (out_of w.now) test
    }
    ensures { PicksAs w.now test yes no result }
{
    if let Some(one) = numbers::sizes::by_sign(w, test, yes, no) {
        return Some(one);
    }
    if let Some(one) = on_sides(w, test, yes, no, false) {
        return Some(one);
    }
    on_sides(w, test, yes, no, true)
}

/// One select for this one and those that it reads.
pub fn shorter(w: &Walk, test: Test, yes: Operand, no: Operand) -> Option<Choice>
    requires {
        WalkOk w.now
        × LiveTest (out_of w.now) test
        × Live (out_of w.now) yes
        × Live (out_of w.now) no
    }
    ensures { PicksAs w.now test yes no result }
{
    if let Some(one) = numbers::shorter(w, test, yes, no) {
        return Some(one);
    }
    if let Some(one) = under(w, test, false, no, yes) {
        return Some(one);
    }
    under(w, test, true, yes, no)
}
