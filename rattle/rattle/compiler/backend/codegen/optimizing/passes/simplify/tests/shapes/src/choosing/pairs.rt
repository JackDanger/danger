// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests of pairs of keys, mostly in loops, whose last tests share their arms.

use crate::lines::{at, bin, branch, give, jump, load, local, open, set, store, words};
use ids::{Case, Label};
use machine::Width;
use mid::{BinOp, Cond, Func, Inst, Otherwise, Reg, Term};
use mid_func::build;
use mid_func::operand::{imm, reg};
use support::run;

const ITEMS: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

/// The first keys decide, unless they are equal. The arm that counts has `more` products besides.
pub fn counted(f: &mut Func, more: u32) {
    let entry = open(f, 2);
    let (item, count) = (local(f), local(f));
    let (a, b) = (local(f), local(f));
    let (c, d) = (local(f), local(f));
    let (head, tie, apart) = (build::label(f), build::label(f), build::label(f));
    let (counts, skips) = (build::label(f), build::label(f));
    let (join, exit) = (build::label(f), build::label(f));
    set(f, item, reg(ITEMS));
    set(f, count, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W64, a, at(item, 0));
    load(f, Width::W64, b, at(item, 8));
    branch(f, head, words(Cond::Eq, a, reg(b)), tie, apart);
    build::start(f, tie);
    load(f, Width::W64, c, at(item, 16));
    load(f, Width::W64, d, at(item, 24));
    branch(f, tie, words(Cond::Ult, c, reg(d)), counts, skips);
    build::start(f, apart);
    branch(f, apart, words(Cond::Ult, a, reg(b)), counts, skips);
    build::start(f, counts);
    for _ in 0..more {
        bin(f, BinOp::Mul, count, reg(count), reg(a));
    }
    bin(f, BinOp::Add, count, reg(count), imm(1));
    jump(f, counts, join);
    build::start(f, skips);
    bin(f, BinOp::Xor, count, reg(count), imm(2));
    jump(f, skips, join);
    build::start(f, join);
    bin(f, BinOp::Add, item, reg(item), imm(32));
    branch(f, join, words(Cond::Ne, item, reg(END)), head, exit);
    build::start(f, exit);
    give(f, exit, reg(count));
}

/// The least item by its two keys. The arms pick the place from which the next turn loads.
pub fn least(f: &mut Func) {
    let entry = open(f, 2);
    let (item, best, count) = (local(f), local(f), local(f));
    let (a, b) = (local(f), local(f));
    let (c, d) = (local(f), local(f));
    let (head, tie, apart) = (build::label(f), build::label(f), build::label(f));
    let (takes, skips) = (build::label(f), build::label(f));
    let (join, exit) = (build::label(f), build::label(f));
    set(f, item, reg(ITEMS));
    set(f, best, reg(END));
    set(f, count, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W64, a, at(item, 0));
    load(f, Width::W64, b, at(best, 0));
    branch(f, head, words(Cond::Eq, a, reg(b)), tie, apart);
    build::start(f, tie);
    load(f, Width::W64, c, at(item, 8));
    load(f, Width::W64, d, at(best, 8));
    branch(f, tie, words(Cond::Ult, c, reg(d)), takes, skips);
    build::start(f, apart);
    branch(f, apart, words(Cond::Ult, a, reg(b)), takes, skips);
    build::start(f, takes);
    set(f, best, reg(item));
    jump(f, takes, join);
    build::start(f, skips);
    bin(f, BinOp::Add, count, reg(count), imm(1));
    jump(f, skips, join);
    build::start(f, join);
    bin(f, BinOp::Add, item, reg(item), imm(16));
    branch(f, join, words(Cond::Ne, item, reg(END)), head, exit);
    build::start(f, exit);
    bin(f, BinOp::Add, count, reg(count), reg(best));
    give(f, exit, reg(count));
}

/// Ends the block with a switch on 0, 1 and 2, which has no default.
fn three_ways(f: &mut Func, from: Label, on: Reg, ways: [Label; 3]) {
    let first = f.ncases;
    for key in 0..3 {
        let to = ways[key];
        let key = key as u64;
        build::push_case(f, Case { key, to });
    }
    let cases = run::from(first, first + 3);
    let otherwise = Otherwise::Stuck;
    build::end(
        f,
        from,
        Term::Switch {
            on,
            cases,
            otherwise,
        },
    );
}

/// Two pairs of keys, with no loop. The first pair that differs tests its key against a bound by
/// `cond`, which gives a tag, and a switch on the tag gives the answer.
pub fn compared(f: &mut Func, cond: Cond) {
    let entry = open(f, 2);
    let (order, answer) = (local(f), local(f));
    let (tags, join) = (build::label(f), build::label(f));
    let mut here = entry;
    for disp in [0, 16] {
        let (a, b) = (local(f), local(f));
        let (apart, alike) = (build::label(f), build::label(f));
        let (below, above) = (build::label(f), build::label(f));
        load(f, Width::W64, a, at(ITEMS, disp));
        load(f, Width::W64, b, at(ITEMS, disp + 8));
        branch(f, here, words(Cond::Ne, a, reg(b)), apart, alike);
        build::start(f, apart);
        branch(f, apart, words(cond, a, reg(END)), below, above);
        build::start(f, below);
        set(f, order, imm(0));
        jump(f, below, tags);
        build::start(f, above);
        set(f, order, imm(2));
        jump(f, above, tags);
        build::start(f, alike);
        here = alike;
    }
    set(f, order, imm(1));
    jump(f, here, tags);
    let arms = [build::label(f), build::label(f), build::label(f)];
    build::start(f, tags);
    three_ways(f, tags, order, arms);
    for k in 0..3 {
        build::start(f, arms[k]);
        set(f, answer, imm((k == 0) as u64));
        jump(f, arms[k], join);
    }
    build::start(f, join);
    give(f, join, reg(answer));
}

/// A select picks the order of two keys, and a switch goes by it, as a match on an `Ordering` does.
/// Two arms add 1 and the other nothing. With `stores`, the first arm also stores.
pub fn ordered(f: &mut Func, stores: bool) {
    let entry = open(f, 2);
    let (item, count) = (local(f), local(f));
    let (a, b) = (local(f), local(f));
    let (apart, order) = (local(f), local(f));
    let (head, less, equal, more) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    let (join, exit) = (build::label(f), build::label(f));
    set(f, item, reg(ITEMS));
    set(f, count, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W64, a, at(item, 0));
    load(f, Width::W64, b, at(item, 8));
    let test = words(Cond::Ult, a, reg(b));
    build::push(
        f,
        Inst::Select {
            test,
            dst: apart,
            yes: imm(0),
            no: imm(2),
        },
    );
    let test = words(Cond::Eq, a, reg(b));
    build::push(
        f,
        Inst::Select {
            test,
            dst: order,
            yes: imm(1),
            no: reg(apart),
        },
    );
    three_ways(f, head, order, [less, equal, more]);
    build::start(f, less);
    if stores {
        store(f, Width::W64, at(item, 0), reg(count));
    }
    bin(f, BinOp::Add, count, reg(count), imm(1));
    jump(f, less, join);
    build::start(f, equal);
    jump(f, equal, join);
    build::start(f, more);
    bin(f, BinOp::Add, count, reg(count), imm(1));
    jump(f, more, join);
    build::start(f, join);
    bin(f, BinOp::Add, item, reg(item), imm(16));
    branch(f, join, words(Cond::Ne, item, reg(END)), head, exit);
    build::start(f, exit);
    give(f, exit, reg(count));
}
