// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A ladder of tests of a narrow value for numbers is written on whole words, which a switch takes.

ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Walk.Conditions use KeptTest, LiveTest };
ghost { from Rattle.simplify.specs.Walk.Told use WalkOk, out_of };

use crate::branches::ladders;
use crate::walk::arith;
use crate::walk::deciding::conditions::unextended;
use crate::walk::deciding::ways;
use crate::walk::state::{Dest, Stage, Walk};
use machine::Width;
use mid::{Operand, Test};
use mid_func::operand::{imm, same};
use support::word;

/// Whether the block ends in a rung of a ladder that is long enough to be joined.
pub fn ends_rung(w: &Walk) -> bool
    requires { WalkOk w.now × Good w.now.f.now }
{
    let least = match w.stage {
        Stage::Early => ladders::MIN_RUNGS,
        Stage::Last => ladders::MIN_LATE_RUNGS,
    };
    ladders::is_in_ladder(w.f, w.analyses, w.block, least)
}

/// The test on a whole word, where it asks for a number.
pub fn widened(w: &mut Walk, test: Test) -> Test
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { KeptTest w.old w.new test result }
{
    let Test::Int {
        cond,
        w: width,
        lhs,
        rhs: Operand::Imm { bits },
    } = test
    else {
        return test;
    };
    if width == Width::W64 || !ways::is_equality(cond) {
        return test;
    }
    let asked = unextended(w.out, &w.t.values, width, lhs);
    let whole = arith::zext(w, Dest::Fresh, width, lhs);
    let found = unextended(w.out, &w.t.values, width, whole);
    if !same(found, asked) || !w.t.values.known_of(whole).fits(width) {
        return test;
    }
    Test::Int {
        cond,
        w: Width::W64,
        lhs: whole,
        rhs: imm(word::low(width, bits)),
    }
}
