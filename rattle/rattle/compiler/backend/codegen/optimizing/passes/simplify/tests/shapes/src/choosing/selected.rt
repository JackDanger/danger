// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pick of a place by a flag that several ways set, and a switch on what a select gives.
use crate::Run;
use crate::lines::{
    at, bin, branch, branches, give, jump, load, local, open, set, store, stores, switches, words,
};
use ids::Case;
use machine::Width;
use mid::{BinOp, Cond, Func, Inst, Otherwise, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const OTHER: Reg = Reg { id: 1 };

const KEY: Reg = Reg { id: 2 };

/// Stores each word at one of two places, by a flag that a tie takes from a second word.
fn parts(f: &mut Func) {
    let entry = open(f, 3);
    let (count, x, y, flag, place) = (local(f), local(f), local(f), local(f), local(f));
    let (head, tie, apart) = (build::label(f), build::label(f), build::label(f));
    let (less, more, known) = (build::label(f), build::label(f), build::label(f));
    let (keep, spare, join) = (build::label(f), build::label(f), build::label(f));
    let exit = build::label(f);
    set(f, count, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W64, x, at(PLACE, 0));
    branch(f, head, words(Cond::Eq, x, reg(KEY)), tie, apart);
    build::start(f, tie);
    load(f, Width::W64, y, at(x, 0));
    branch(f, tie, words(Cond::Ult, y, reg(KEY)), less, more);
    build::start(f, apart);
    branch(f, apart, words(Cond::Ult, x, reg(KEY)), less, more);
    for (block, number) in [(less, 1), (more, 0)] {
        build::start(f, block);
        set(f, flag, imm(number));
        jump(f, block, known);
    }
    build::start(f, known);
    let test = Test::Int {
        cond: Cond::Eq,
        w: Width::W8,
        lhs: reg(flag),
        rhs: imm(0),
    };
    branch(f, known, test, keep, spare);
    for (block, to) in [(keep, PLACE), (spare, OTHER)] {
        build::start(f, block);
        set(f, place, reg(to));
        jump(f, block, join);
    }
    build::start(f, join);
    store(f, Width::W64, at(place, 16), reg(x));
    bin(f, BinOp::Add, count, reg(count), reg(flag));
    branch(f, join, words(Cond::Ult, count, imm(100)), head, exit);
    build::start(f, exit);
    give(f, exit, reg(count));
}

/// Picks a number by a switch on a select of 0 or 2, or with `loaded` on a byte.
fn switched(f: &mut Func, loaded: bool) {
    let entry = open(f, 3);
    let (key, picked) = (local(f), local(f));
    let exit = build::label(f);
    if loaded {
        load(f, Width::W8, key, at(PLACE, 0));
    } else {
        let test = words(Cond::Ult, KEY, reg(OTHER));
        let (dst, yes, no) = (key, imm(0), imm(2));
        build::push(f, Inst::Select { test, dst, yes, no });
    }
    for key in 0..3 {
        let to = build::label(f);
        build::push_case(f, Case { key, to });
    }
    let end = Term::Switch {
        on: key,
        cases: support::run::from(0, 3),
        otherwise: Otherwise::Stuck,
    };
    build::end(f, entry, end);
    for k in 0..3 {
        let case = f.cases[k];
        build::start(f, case.to);
        set(f, picked, imm(7 * case.key + 3));
        jump(f, case.to, exit);
    }
    build::start(f, exit);
    give(f, exit, reg(picked));
}

pub fn cases(r: &mut Run) {
    parts(&mut r.f);
    let f = r.simplified(false);
    assert!(branches(f) == 2 && stores(f, Width::W64) == 1);
    for loaded in [false, true] {
        switched(&mut r.f, loaded);
        assert!((switches(r.simplified(false)) == 1) == loaded);
    }
}
