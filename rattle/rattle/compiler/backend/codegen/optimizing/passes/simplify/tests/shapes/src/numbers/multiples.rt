// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A test of whether a number divides a word, where the remainder is not wanted itself.
use crate::Run;
use crate::lines::{at, branch, give, jump, local, open, store, tests_of, words};
use machine::{Size, Width};
use mid::{Cond, DivOp, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const WORD: Reg = Reg { id: 1 };

/// Stores 1, or the remainder by `by`, where that is not 0.
fn unless_multiple(f: &mut Func, by: u64, keeps: bool) {
    let entry = open(f, 2);
    let rest = local(f);
    let (kept, out) = (build::label(f), build::label(f));
    let line = Inst::Div {
        op: DivOp::Rem,
        s: Size::S64,
        dst: rest,
        lhs: reg(WORD),
        rhs: imm(by),
    };
    build::push(f, line);
    branch(f, entry, words(Cond::Eq, rest, imm(0)), out, kept);
    build::start(f, kept);
    let stored = if keeps { reg(rest) } else { imm(1) };
    store(f, Width::W64, at(PLACE, 0), stored);
    jump(f, kept, out);
    build::start(f, out);
    give(f, out, imm(0));
}

fn tests_quotient(f: &Func, by: u64) -> bool {
    tests_of(f, u64::MAX / by).0 + tests_of(f, u64::MAX / by + 1).0 == 1
}

pub fn cases(r: &mut Run) {
    for (by, keeps) in [(7, false), (10, false), (7, true)] {
        unless_multiple(&mut r.f, by, keeps);
        assert!(tests_quotient(r.simplified(false), by) != keeps);
    }
}
