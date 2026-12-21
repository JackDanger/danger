// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// The second key of a pivot that was touched before the loop is loaded ahead of the tie's branch.
use crate::Run;
use crate::lines::{at, bin, branch, branches, give, jump, load, local, open, set, store, words};
use machine::Width;
use mid::{BinOp, Cond, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PIVOT: Reg = Reg { id: 0 };

const ITEM: Reg = Reg { id: 1 };

fn below(f: &mut Func, dst: Reg, lhs: Reg, rhs: Reg) {
    let test = words(Cond::Ult, lhs, reg(rhs));
    build::push(f, Inst::Set { test, dst });
}

/// Counts the items below the pivot, after a store at that distance from it.
fn counts(f: &mut Func, touched: i32) {
    let entry = open(f, 3);
    let (head, tie, order) = (build::label(f), build::label(f), build::label(f));
    let (join, after) = (build::label(f), build::label(f));
    let (count, key, least, flag) = (local(f), local(f), local(f), local(f));
    store(f, Width::W64, at(PIVOT, touched), imm(5));
    set(f, count, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W64, key, at(ITEM, 0));
    load(f, Width::W64, least, at(PIVOT, 0));
    branch(f, head, words(Cond::Eq, key, reg(least)), tie, order);
    build::start(f, tie);
    load(f, Width::W64, least, at(PIVOT, 8));
    below(f, flag, ITEM, least);
    jump(f, tie, join);
    build::start(f, order);
    below(f, flag, key, least);
    jump(f, order, join);
    build::start(f, join);
    bin(f, BinOp::Add, count, reg(count), reg(flag));
    store(f, Width::W64, at(ITEM, 0), reg(count));
    bin(f, BinOp::Add, ITEM, reg(ITEM), imm(8));
    branch(
        f,
        join,
        words(Cond::Ult, ITEM, reg(Reg { id: 2 })),
        head,
        after,
    );
    build::start(f, after);
    give(f, after, reg(count));
}

pub fn cases(r: &mut Run) {
    counts(&mut r.f, 8);
    assert!(branches(r.simplified(false)) == 1);
    counts(&mut r.f, 16);
    assert!(branches(r.simplified(false)) == 2);
}
