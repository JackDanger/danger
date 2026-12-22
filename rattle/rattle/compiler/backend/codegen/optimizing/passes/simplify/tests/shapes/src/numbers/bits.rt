// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A walk over the set bits of words.

use crate::Run;
use crate::lines::{at, bin, branch, give, jump, load, local, loops, open, set, words};
use machine::Width;
use mid::{BinOp, Cond, Func, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const START: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

/// Takes the next word when none of this one is left, which is `op` of it and the number below.
fn walks(f: &mut Func, op: BinOp) {
    let entry = open(f, 2);
    let (place, left, sum, below) = (local(f), local(f), local(f), local(f));
    let (head, empty, refill) = (build::label(f), build::label(f), build::label(f));
    let (some, after) = (build::label(f), build::label(f));
    set(f, place, reg(START));
    set(f, left, imm(0));
    set(f, sum, imm(1));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Eq, left, imm(0)), empty, some);
    build::start(f, empty);
    branch(f, empty, words(Cond::Eq, place, reg(END)), after, refill);
    build::start(f, refill);
    load(f, Width::W64, left, at(place, 0));
    bin(f, BinOp::Add, place, reg(place), imm(8));
    jump(f, refill, head);
    build::start(f, some);
    bin(f, BinOp::Mul, sum, reg(sum), reg(left));
    bin(f, BinOp::Sub, below, reg(left), imm(1));
    bin(f, op, left, reg(left), reg(below));
    jump(f, some, head);
    build::start(f, after);
    give(f, after, reg(sum));
}

pub fn cases(r: &mut Run) {
    walks(&mut r.f, BinOp::And);
    assert!(loops(r.simplified(true)) == 2);
    walks(&mut r.f, BinOp::Mul);
    assert!(loops(r.simplified(true)) == 1);
}
