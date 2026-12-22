// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Two tests of the same floats in a row.
use crate::Run;
use crate::lines::{at, branch, branches, give, jump, load, open, store};
use ids::Class;
use machine::{Float, Width};
use mid::{FloatCond, Func, Reg, Test};
use mid_func::build;
use mid_func::operand::imm;

const PLACE: Reg = Reg { id: 0 };

fn loaded(f: &mut Func, disp: i32) -> Reg {
    let dst = build::fresh(f, Class::Float);
    load(f, Width::W64, dst, at(PLACE, disp));
    dst
}

fn floats(cond: FloatCond, lhs: Reg, rhs: Reg) -> Test {
    let f = Float::F64;
    Test::Float { cond, f, lhs, rhs }
}

/// Stores where `b first a` fails and `a < b` has the outcome.
fn stores(f: &mut Func, first: FloatCond, outcome: bool) {
    let entry = open(f, 1);
    let (a, b) = (loaded(f, 0), loaded(f, 8));
    let (second, rest, met) = (build::label(f), build::label(f), build::label(f));
    branch(f, entry, floats(first, b, a), met, second);
    build::start(f, second);
    let (yes, no) = if outcome { (rest, met) } else { (met, rest) };
    branch(f, second, floats(FloatCond::Lt, a, b), yes, no);
    build::start(f, rest);
    store(f, Width::W64, at(PLACE, 16), imm(1));
    jump(f, rest, met);
    build::start(f, met);
    give(f, met, imm(0));
}

pub fn cases(r: &mut Run) {
    // Where both tests fail, the two are equal or have no order, which no one test says.
    for (first, outcome, left) in [
        (FloatCond::Lt, true, 1),
        (FloatCond::Le, true, 1),
        (FloatCond::Lt, false, 2),
        (FloatCond::Le, false, 2),
    ] {
        stores(&mut r.f, first, outcome);
        assert!(branches(r.simplified(false)) == left);
    }
}
