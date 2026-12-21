// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A join that tests the order which its ways bring.
use crate::Run;
use crate::lines::{at, bin, branch, give, jump, load, local, open, selects, set, words};
use machine::Width;
use mid::{BinOp, Cond, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

const KEY: Reg = Reg { id: 2 };

fn order(f: &mut Func, dst: Reg, word: Reg) {
    let pick = Inst::Select {
        test: words(Cond::Ult, word, reg(KEY)),
        dst,
        yes: imm(0),
        no: imm(2),
    };
    build::push(f, pick);
}

/// Counts the pairs of words that go before the key, and with `adds` adds the order itself.
fn counts_less(f: &mut Func, adds: bool) {
    let entry = open(f, 3);
    let (place, count, word, found, less) = (local(f), local(f), local(f), local(f), local(f));
    let (round, tie, join) = (build::label(f), build::label(f), build::label(f));
    let after = build::label(f);
    set(f, place, reg(PLACE));
    set(f, count, imm(0));
    jump(f, entry, round);
    build::start(f, round);
    load(f, Width::W64, word, at(place, 0));
    order(f, found, word);
    branch(f, round, words(Cond::Eq, word, reg(KEY)), tie, join);
    build::start(f, tie);
    for disp in [8, 16, 24] {
        let more = local(f);
        load(f, Width::W64, more, at(place, disp));
        bin(f, BinOp::Mul, word, reg(word), reg(more));
    }
    order(f, found, word);
    jump(f, tie, join);
    build::start(f, join);
    let flag = Inst::Set {
        test: words(Cond::Eq, found, imm(0)),
        dst: less,
    };
    build::push(f, flag);
    bin(f, BinOp::Mul, count, reg(count), reg(KEY));
    bin(f, BinOp::Add, count, reg(count), reg(less));
    if adds {
        bin(f, BinOp::Add, count, reg(count), reg(found));
    }
    bin(f, BinOp::Add, place, reg(place), imm(32));
    branch(f, join, words(Cond::Ult, place, reg(END)), round, after);
    build::start(f, after);
    give(f, after, reg(count));
}

pub fn cases(r: &mut Run) {
    counts_less(&mut r.f, false);
    assert!(selects(r.simplified(true)) == 0);
    counts_less(&mut r.f, true);
    assert!(selects(r.simplified(true)) > 0);
}
