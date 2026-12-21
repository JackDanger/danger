// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A tie between first keys, whose arm loads a word that the code after it may load too.
use crate::Run;
use crate::lines::{at, bin, branch, branches, give, jump, load, local, open, set, store, words};
use machine::Width;
use mid::{BinOp, Cond, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const END: Reg = Reg { id: 1 };

const OUT: Reg = Reg { id: 2 };

/// Counts the pairs below a pair in registers, and copies the word at `moved` of each.
fn counts(f: &mut Func, moved: i32) {
    let entry = open(f, 5);
    let (place, count, flag) = (local(f), local(f), local(f));
    let (first, second, word) = (local(f), local(f), local(f));
    let (head, body, out) = (build::label(f), build::label(f), build::label(f));
    let (tie, apart, join) = (build::label(f), build::label(f), build::label(f));
    set(f, place, reg(Reg { id: 0 }));
    set(f, count, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, place, reg(END)), body, out);
    build::start(f, body);
    load(f, Width::W64, first, at(place, 0));
    let low = reg(Reg { id: 3 });
    branch(f, body, words(Cond::Eq, first, low), tie, apart);
    build::start(f, tie);
    load(f, Width::W64, second, at(place, 8));
    let test = words(Cond::Ult, second, reg(Reg { id: 4 }));
    build::push(f, Inst::Set { test, dst: flag });
    jump(f, tie, join);
    build::start(f, apart);
    let test = words(Cond::Ult, first, low);
    build::push(f, Inst::Set { test, dst: flag });
    jump(f, apart, join);
    build::start(f, join);
    load(f, Width::W64, word, at(place, moved));
    store(f, Width::W64, at(OUT, 0), reg(word));
    bin(f, BinOp::Add, count, reg(count), reg(flag));
    bin(f, BinOp::Add, place, reg(place), imm(24));
    jump(f, join, head);
    build::start(f, out);
    give(f, out, reg(count));
}

pub fn cases(r: &mut Run) {
    counts(&mut r.f, 16);
    let kept = branches(r.simplified(false));
    counts(&mut r.f, 8);
    assert!(branches(r.simplified(false)) < kept);
}
