// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A test that chooses between two inner loops leaves the outer one, if that keeps its operand.

use crate::Run;
use crate::lines::{at, bin, branch, done, jump, load, local, loops, open, set, store, words};
use ids::Label;
use machine::Width;
use mid::{BinOp, Cond, Func, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const ROWS: Reg = Reg { id: 1 };

const LEN: Reg = Reg { id: 2 };

/// Follows links from `PLACE`, and marks each with `mark`.
fn follow(f: &mut Func, entry: Label, next: Label, mark: u64) {
    let (turn, link) = (build::label(f), local(f));
    build::start(f, entry);
    load(f, Width::W64, link, at(PLACE, 0));
    jump(f, entry, turn);
    build::start(f, turn);
    store(f, Width::W64, at(link, 8), imm(mark));
    load(f, Width::W64, link, at(link, 0));
    branch(f, turn, words(Cond::Ne, link, imm(0)), turn, next);
}

fn rows(f: &mut Func, grows: bool) {
    let entry = open(f, 3);
    let (head, next, after) = (build::label(f), build::label(f), build::label(f));
    let (long, short) = (build::label(f), build::label(f));
    let row = local(f);
    set(f, row, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Uge, LEN, imm(16)), long, short);
    follow(f, long, next, 1);
    follow(f, short, next, 2);
    build::start(f, next);
    bin(f, BinOp::Add, LEN, reg(LEN), imm(grows as u64));
    bin(f, BinOp::Add, row, reg(row), imm(1));
    branch(f, next, words(Cond::Ult, row, reg(ROWS)), head, after);
    build::start(f, after);
    done(f, after);
}

pub fn cases(r: &mut Run) {
    rows(&mut r.f, false);
    assert!(loops(r.simplified(true)) == 4);
    rows(&mut r.f, true);
    assert!(loops(r.simplified(true)) == 3);
}
