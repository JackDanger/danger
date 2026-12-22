// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Selects inside selects, and a join that only hands its values on.

use crate::Run;
use crate::lines::{at, bin, branch, branches, give, jump, load, local, open, selects, set, words};
use machine::Width;
use mid::{BinOp, Cond, Func, Inst, Operand, Reg, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

fn loaded(f: &mut Func, disp: i32) -> Reg {
    let dst = local(f);
    load(f, Width::W64, dst, at(PLACE, disp));
    dst
}

fn select(f: &mut Func, test: Test, yes: Operand, no: Operand) -> Operand {
    let dst = local(f);
    build::push(f, Inst::Select { test, dst, yes, no });
    reg(dst)
}

/// `a` where less, and `b` where greater or equal. With `apart`, the last test is of another word.
fn three_ways(f: &mut Func, apart: bool) {
    let entry = open(f, 2);
    let (x, y, a, b) = (loaded(f, 0), loaded(f, 8), loaded(f, 16), loaded(f, 24));
    let last = if apart { END } else { y };
    let equal = select(f, words(Cond::Eq, x, reg(last)), reg(b), reg(a));
    let greater = select(f, words(Cond::Ugt, x, reg(y)), reg(b), equal);
    let less = select(f, words(Cond::Ult, x, reg(y)), reg(a), greater);
    give(f, entry, less);
}

fn merged(r: &mut Run) {
    three_ways(&mut r.f, false);
    assert!(selects(r.simplified(false)) == 1);
    three_ways(&mut r.f, true);
    assert!(selects(r.simplified(false)) == 3);
}

/// A loop that adds a place, or the next one: two of the three ways meet before the third.
fn handed_on(r: &mut Run) {
    let f = &mut r.f;
    let entry = open(f, 2);
    let (i, sum, inner, outer) = (local(f), local(f), local(f), local(f));
    let (head, body, second, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    let (below, above, equal) = (build::label(f), build::label(f), build::label(f));
    let (join, latch) = (build::label(f), build::label(f));
    set(f, i, imm(0));
    set(f, sum, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, i, reg(END)), body, exit);
    build::start(f, body);
    let (x, y, place) = (loaded(f, 0), loaded(f, 8), loaded(f, 16));
    bin(f, BinOp::Xor, x, reg(x), reg(sum));
    branch(f, body, words(Cond::Ult, x, reg(y)), below, second);
    build::start(f, second);
    branch(f, second, words(Cond::Ult, y, reg(x)), above, equal);
    build::start(f, below);
    set(f, inner, reg(place));
    jump(f, below, join);
    build::start(f, above);
    bin(f, BinOp::Add, inner, reg(place), imm(1));
    jump(f, above, join);
    build::start(f, join);
    set(f, outer, reg(inner));
    jump(f, join, latch);
    build::start(f, equal);
    set(f, outer, reg(place));
    jump(f, equal, latch);
    build::start(f, latch);
    bin(f, BinOp::Add, sum, reg(sum), reg(outer));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    jump(f, latch, head);
    build::start(f, exit);
    give(f, exit, reg(sum));
    assert!(branches(r.simplified(false)) <= 2);
}

pub fn all(r: &mut Run) {
    merged(r);
    handed_on(r);
}
