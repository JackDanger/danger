// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Counters that pass through a join with one way in don't make a test wait for the turn before.
use crate::Run;
use crate::lines::{at, bin, branch, branches, give, jump, load, local, open, set, words};
use ids::Class;
use machine::{Float, Width};
use mid::{BinOp, Cond, FloatCond, Func, Inst, Reg, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

const OTHER_END: Reg = Reg { id: 2 };

fn flag(f: &mut Func, cond: FloatCond, lhs: Reg, rhs: Reg) -> Reg {
    let dst = local(f);
    let test = Test::Float {
        cond,
        f: Float::F64,
        lhs,
        rhs,
    };
    build::push(f, Inst::Set { test, dst });
    dst
}

/// Mixes into a sum the greater of two doubles, whose places come with a tag, as from a `zip`.
fn zipped(f: &mut Func) {
    let entry = open(f, 3);
    let (one, two, tag, sum, word) = (local(f), local(f), local(f), local(f), local(f));
    let (x, y) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    let most = build::fresh(f, Class::Float);
    let (head, second, some) = (build::label(f), build::label(f), build::label(f));
    let (none, join, body) = (build::label(f), build::label(f), build::label(f));
    let (left, right, rest) = (build::label(f), build::label(f), build::label(f));
    let exit = build::label(f);
    set(f, one, reg(PLACE));
    set(f, two, reg(END));
    set(f, sum, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, one, reg(END)), second, none);
    build::start(f, second);
    bin(f, BinOp::Add, one, reg(one), imm(8));
    branch(f, second, words(Cond::Ult, two, reg(OTHER_END)), some, none);
    build::start(f, some);
    bin(f, BinOp::Add, two, reg(two), imm(8));
    set(f, tag, imm(1));
    jump(f, some, join);
    build::start(f, none);
    set(f, tag, imm(0));
    jump(f, none, join);
    build::start(f, join);
    branch(f, join, words(Cond::Eq, tag, imm(0)), exit, body);
    build::start(f, body);
    load(f, Width::W64, x, at(one, 0));
    load(f, Width::W64, y, at(two, 0));
    let (below, unordered) = (flag(f, FloatCond::Lt, y, x), flag(f, FloatCond::Ne, y, y));
    bin(f, BinOp::Or, below, reg(below), reg(unordered));
    branch(f, body, words(Cond::Ne, below, imm(0)), left, right);
    for (block, value) in [(left, x), (right, y)] {
        build::start(f, block);
        set(f, most, reg(value));
        jump(f, block, rest);
    }
    build::start(f, rest);
    set(f, word, reg(most));
    bin(f, BinOp::Mul, sum, reg(sum), imm(31));
    bin(f, BinOp::Xor, sum, reg(sum), reg(word));
    jump(f, rest, head);
    build::start(f, exit);
    give(f, exit, reg(sum));
}

pub fn cases(r: &mut Run) {
    zipped(&mut r.f);
    assert!(branches(r.simplified(false)) <= 4);
}
