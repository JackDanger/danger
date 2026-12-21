// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A partition, which picks a place and counts by the order of two keys.

use crate::Run;
use crate::lines::{
    at, bin, branch, branches, done, give, jump, load, local, open, set, store, stores, switches,
    words,
};
use ids::{Case, Label};
use machine::{Scale, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Otherwise, Reg, Term};
use mid_func::build;
use mid_func::operand::{imm, reg};

const ITEMS: Reg = Reg { id: 0 };

const SPARE: Reg = Reg { id: 1 };

const FIRST: Reg = Reg { id: 2 };

const SECOND: Reg = Reg { id: 3 };

fn item(base: Reg, index: Reg) -> Addr {
    Addr {
        base: Base::Reg { reg: base },
        index: Index::Scaled {
            reg: index,
            scale: Scale::X8,
        },
        disp: 0,
    }
}

/// Ends `from` with the tests that set `order` to 0, 1 or 2, and starts the block where they meet.
fn compare(f: &mut Func, from: Label, order: Reg, x: Reg, y: Reg) -> Label {
    let (less, more, both) = (build::label(f), build::label(f), build::label(f));
    let (same, known) = (build::label(f), build::label(f));
    branch(f, from, words(Cond::Ult, x, reg(y)), less, more);
    for (block, number) in [(less, 0), (more, 2)] {
        build::start(f, block);
        set(f, order, imm(number));
        jump(f, block, both);
    }
    build::start(f, both);
    branch(f, both, words(Cond::Eq, x, reg(y)), same, known);
    build::start(f, same);
    set(f, order, imm(1));
    jump(f, same, known);
    build::start(f, known);
    known
}

/// Stores each first key at one of two places, by how the keys stand to the pivot's. The second is
/// loaded only for a tie.
fn partition(f: &mut Func) {
    let entry = open(f, 4);
    let (next, kept, moved) = (local(f), local(f), local(f));
    let (x, y, order) = (local(f), local(f), local(f));
    let (flag, place) = (local(f), local(f));
    let (head, tie, known) = (build::label(f), build::label(f), build::label(f));
    let (keep, spare, join) = (build::label(f), build::label(f), build::label(f));
    let exit = build::label(f);
    for counter in [next, kept, moved] {
        set(f, counter, imm(0));
    }
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W64, x, item(ITEMS, next));
    let first = compare(f, head, order, x, FIRST);
    branch(f, first, words(Cond::Eq, order, imm(1)), tie, known);
    build::start(f, tie);
    load(f, Width::W64, y, at(x, 0));
    let second = compare(f, tie, order, y, SECOND);
    jump(f, second, known);
    build::start(f, known);
    branch(f, known, words(Cond::Eq, order, imm(0)), keep, spare);
    for (block, number, addr) in [(keep, 1, item(ITEMS, kept)), (spare, 0, item(SPARE, moved))] {
        build::start(f, block);
        build::push(f, Inst::Lea { dst: place, addr });
        set(f, flag, imm(number));
        jump(f, block, join);
    }
    build::start(f, join);
    store(f, Width::W64, at(place, 0), reg(x));
    bin(f, BinOp::Add, kept, reg(kept), reg(flag));
    bin(f, BinOp::Xor, flag, reg(flag), imm(1));
    bin(f, BinOp::Add, moved, reg(moved), reg(flag));
    bin(f, BinOp::Add, next, reg(next), imm(1));
    branch(f, join, words(Cond::Ult, next, reg(SECOND)), head, exit);
    build::start(f, exit);
    give(f, exit, reg(kept));
}

/// Switches on a number that a test picked, below a branch on that test or on another.
fn settled(f: &mut Func, asked: Reg) {
    let entry = open(f, 4);
    let key = local(f);
    let (below, exit) = (build::label(f), build::label(f));
    let pick = Inst::Select {
        test: words(Cond::Ult, FIRST, reg(SECOND)),
        dst: key,
        yes: imm(3),
        no: imm(5),
    };
    build::push(f, pick);
    store(f, Width::W64, at(ITEMS, 0), reg(key));
    branch(f, entry, words(Cond::Ult, asked, reg(SECOND)), below, exit);
    build::start(f, below);
    for key in 0..8 {
        let to = build::label(f);
        build::push_case(f, Case { key, to });
    }
    let end = Term::Switch {
        on: key,
        cases: support::run::from(0, 8),
        otherwise: Otherwise::Stuck,
    };
    build::end(f, below, end);
    for k in 0..8 {
        let case = f.cases[k];
        build::start(f, case.to);
        store(f, Width::W64, at(SPARE, 8 * k as i32), imm(case.key));
        jump(f, case.to, exit);
    }
    build::start(f, exit);
    done(f, exit);
}

pub fn cases(r: &mut Run) {
    partition(&mut r.f);
    let f = r.simplified(false);
    assert!(stores(f, Width::W64) == 1 && branches(f) == 2);
    for (asked, ends) in [(FIRST, 1), (SPARE, 2)] {
        settled(&mut r.f, asked);
        let f = r.simplified(false);
        assert!(branches(f) + switches(f) == ends);
    }
}
