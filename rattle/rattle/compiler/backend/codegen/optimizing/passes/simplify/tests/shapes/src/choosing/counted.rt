// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A match on two keys that share an arm, and a sum that skips only what is 0.
use crate::Run;
use crate::lines::{
    at, bin, branch, branches, give, jump, load, local, open, selects, set, switches, words,
};
use ids::Case;
use machine::Width;
use mid::{BinOp, Cond, Func, Otherwise, Reg, Term};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

/// Counts the bytes that are 0 or 3.
fn counted(f: &mut Func) {
    let entry = open(f, 2);
    let (place, count, key, flag) = (local(f), local(f), local(f), local(f));
    let (head, hit, miss) = (build::label(f), build::label(f), build::label(f));
    let (join, exit) = (build::label(f), build::label(f));
    set(f, place, reg(PLACE));
    set(f, count, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W8, key, at(place, 0));
    for key in [0, 3] {
        build::push_case(f, Case { key, to: hit });
    }
    let end = Term::Switch {
        on: key,
        cases: support::run::from(0, 2),
        otherwise: Otherwise::Goto { to: miss },
    };
    build::end(f, head, end);
    for (block, number) in [(hit, 1), (miss, 0)] {
        build::start(f, block);
        set(f, flag, imm(number));
        jump(f, block, join);
    }
    build::start(f, join);
    bin(f, BinOp::Add, count, reg(count), reg(flag));
    bin(f, BinOp::Add, place, reg(place), imm(8));
    branch(f, join, words(Cond::Ult, place, reg(END)), head, exit);
    build::start(f, exit);
    give(f, exit, reg(count));
}

/// Adds a byte to the argument unless it is 0.
fn skipped(f: &mut Func) {
    let entry = open(f, 2);
    let (sum, byte) = (local(f), local(f));
    let (add, exit) = (build::label(f), build::label(f));
    set(f, sum, reg(END));
    load(f, Width::W8, byte, at(PLACE, 0));
    branch(f, entry, words(Cond::Eq, byte, imm(0)), exit, add);
    build::start(f, add);
    bin(f, BinOp::Add, sum, reg(sum), reg(byte));
    jump(f, add, exit);
    build::start(f, exit);
    give(f, exit, reg(sum));
}

pub fn cases(r: &mut Run) {
    counted(&mut r.f);
    let f = r.simplified(false);
    // The loop runs four turns at a time, each with its way out.
    assert!(switches(f) == 0 && branches(f) <= 5);
    skipped(&mut r.f);
    let f = r.simplified(false);
    assert!(branches(f) + selects(f) == 0);
}
