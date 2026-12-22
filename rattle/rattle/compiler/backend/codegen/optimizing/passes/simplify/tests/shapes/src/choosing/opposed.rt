// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Branches that become selects though a flag says the opposite or a tie follows.

use crate::Run;
use crate::lines::{
    at, bin, branch, branches, give, jump, load, local, open, selects, set, store, words,
};
use ids::Label;
use machine::Width;
use mid::{BinOp, Cond, Func, Inst, Reg, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const OTHER: Reg = Reg { id: 1 };

const KEY: Reg = Reg { id: 2 };

/// Ends `from` with a test that sets `order` and leaves for `known`, and starts the next block.
fn link(f: &mut Func, from: Label, test: Test, order: Reg, number: u64, known: Label) -> Label {
    let (taken, next) = (build::label(f), build::label(f));
    branch(f, from, test, taken, next);
    build::start(f, taken);
    set(f, order, imm(number));
    jump(f, taken, known);
    build::start(f, next);
    next
}

/// Counts the pairs that are below the key by their order, and stores the others elsewhere.
fn parts(f: &mut Func) {
    let entry = open(f, 3);
    let (count, x, y, order) = (local(f), local(f), local(f), local(f));
    let (flag, place) = (local(f), local(f));
    let (head, known, exit) = (build::label(f), build::label(f), build::label(f));
    let (keep, spare, join) = (build::label(f), build::label(f), build::label(f));
    set(f, count, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W64, x, at(PLACE, 0));
    let above = link(f, head, words(Cond::Ult, x, reg(KEY)), order, 0, known);
    let tie = link(f, above, words(Cond::Ult, KEY, reg(x)), order, 2, known);
    load(f, Width::W64, y, at(PLACE, 8));
    let later = link(f, tie, words(Cond::Ult, y, reg(OTHER)), order, 0, known);
    let same = link(f, later, words(Cond::Ult, OTHER, reg(y)), order, 2, known);
    set(f, order, imm(1));
    jump(f, same, known);
    build::start(f, known);
    let test = words(Cond::Eq, order, imm(0));
    build::push(f, Inst::Set { test, dst: flag });
    branch(f, known, words(Cond::Ne, order, imm(0)), keep, spare);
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

/// Picks by whether a select of 0 or 2 is below `most`.
fn below_most(f: &mut Func, most: u64) {
    let entry = open(f, 3);
    let (order, dst) = (local(f), local(f));
    let lines = [
        (words(Cond::Ult, KEY, reg(OTHER)), order, imm(0), imm(2)),
        (
            words(Cond::Ult, order, imm(most)),
            dst,
            reg(KEY),
            reg(PLACE),
        ),
    ];
    for (test, dst, yes, no) in lines {
        build::push(f, Inst::Select { test, dst, yes, no });
    }
    give(f, entry, reg(dst));
}

/// Stores 5 where a word is below the key, 9 where it is above, and on a tie another word. With
/// `other` the second test is of another pair.
fn ties(f: &mut Func, other: bool) {
    let entry = open(f, 3);
    let (x, term) = (local(f), local(f));
    let (head, join, exit) = (build::label(f), build::label(f), build::label(f));
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W64, x, at(PLACE, 0));
    let second = link(f, head, words(Cond::Ult, x, reg(KEY)), term, 5, join);
    let against = if other { OTHER } else { KEY };
    let tie = link(f, second, words(Cond::Ne, x, reg(against)), term, 9, join);
    load(f, Width::W64, term, at(x, 0));
    jump(f, tie, join);
    build::start(f, join);
    store(f, Width::W64, at(OTHER, 0), reg(term));
    load(f, Width::W8, term, at(PLACE, 8));
    branch(f, join, words(Cond::Ne, term, imm(0)), head, exit);
    build::start(f, exit);
    give(f, exit, imm(0));
}

pub fn cases(r: &mut Run) {
    below_most(&mut r.f, 2);
    assert!(selects(r.simplified(false)) == 1);
    parts(&mut r.f);
    assert!(branches(r.simplified(false)) == 2);
    ties(&mut r.f, false);
    assert!(branches(r.simplified(false)) == 2);
    ties(&mut r.f, true);
    assert!(branches(r.simplified(false)) == 3);
}
