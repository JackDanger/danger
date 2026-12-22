// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The load of an item rises above the tests of its keys, where each way makes it, and the tests
//! are then flattened.

use crate::Run;
use crate::lines::{at, bin, branch, branches, give, jump, load, local, open, set, store, words};
use ids::Label;
use machine::Width;
use mid::{BinOp, Cond, Func, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

const KEY: Reg = Reg { id: 2 };

const OUT: Reg = Reg { id: 3 };

fn arm(f: &mut Func, b: Label, item: Reg, disp: i32, flag: Reg, bit: u64, join: Label) {
    build::start(f, b);
    load(f, Width::W64, item, at(PLACE, disp));
    set(f, flag, imm(bit));
    jump(f, b, join);
}

/// Each turn orders two keys of 32 bits, and moves the item, or in one arm the word at `other`.
fn partition(f: &mut Func, other: i32) {
    let entry = open(f, 4);
    let (first, second, item, flag, count) = (local(f), local(f), local(f), local(f), local(f));
    set(f, count, imm(0));
    let (head, middle, last) = (build::label(f), build::label(f), build::label(f));
    let (less, more, join, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W32, first, at(PLACE, 0));
    branch(f, head, words(Cond::Ult, first, reg(KEY)), less, middle);
    build::start(f, middle);
    branch(f, middle, words(Cond::Ugt, first, reg(KEY)), more, last);
    build::start(f, last);
    load(f, Width::W32, second, at(PLACE, 4));
    branch(f, last, words(Cond::Ult, second, reg(END)), less, more);
    arm(f, less, item, 0, flag, 1, join);
    arm(f, more, item, other, flag, 0, join);
    build::start(f, join);
    store(f, Width::W64, at(OUT, 0), reg(item));
    bin(f, BinOp::Add, count, reg(count), reg(flag));
    bin(f, BinOp::Add, PLACE, reg(PLACE), imm(24));
    branch(f, join, words(Cond::Ne, PLACE, reg(END)), head, exit);
    build::start(f, exit);
    give(f, exit, reg(count));
}

pub fn cases(r: &mut Run) {
    partition(&mut r.f, 0);
    assert!(branches(r.simplified(false)) == 1);
    partition(&mut r.f, 16);
    assert!(branches(r.simplified(false)) > 1);
}
