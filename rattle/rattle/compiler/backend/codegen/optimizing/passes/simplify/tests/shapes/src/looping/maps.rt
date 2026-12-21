// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop with an arm too long for the early rounds, after a loop that walks a list.

use crate::Run;
use crate::lines::{at, bin, branch, give, jump, load, local, open, selects, set, words};
use ids::Label;
use machine::Width;
use mid::{BinOp, Cond, Func, LaneOp, Reg};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};

const NODE: Reg = Reg { id: 0 };

const LEFT: Reg = Reg { id: 1 };

fn next(f: &mut Func, from: Label) -> Label {
    let to = build::label(f);
    jump(f, from, to);
    build::start(f, to);
    to
}

/// Walks to the last node, if `walks`, and adds up twelve lines' work on each odd number.
fn odd_numbers(f: &mut Func, walks: bool) {
    let entry = open(f, 2);
    let mut ready = entry;
    if walks {
        let walk = next(f, entry);
        let later = local(f);
        load(f, Width::W64, later, at(NODE, -8));
        let (again, out) = (build::label(f), build::label(f));
        branch(f, walk, words(Cond::Ne, later, imm(0)), again, out);
        build::start(f, again);
        set(f, NODE, reg(later));
        jump(f, again, walk);
        build::start(f, out);
        ready = out;
    }
    let total = local(f);
    set(f, total, imm(0));
    let head = next(f, ready);
    let (body, arm, skip, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    branch(f, head, words(Cond::Eq, LEFT, imm(0)), exit, body);
    build::start(f, body);
    bin(f, BinOp::Sub, LEFT, reg(LEFT), imm(1));
    let (x, odd) = (local(f), local(f));
    load(f, Width::W32, x, at(NODE, 0));
    bin(f, BinOp::Add, NODE, reg(NODE), imm(4));
    bin(f, BinOp::And, odd, reg(x), imm(1));
    branch(f, body, words(Cond::Ne, odd, imm(0)), arm, skip);
    build::start(f, arm);
    let y = local(f);
    set(f, y, reg(x));
    for k in 0..4 {
        bin(f, BinOp::Xor, y, reg(y), imm(3 + k));
        bin(f, BinOp::Shl, y, reg(y), imm(1));
        bin(f, BinOp::Add, y, reg(y), imm(5 + k));
    }
    bin(f, BinOp::Add, total, reg(total), reg(y));
    jump(f, arm, head);
    build::start(f, skip);
    jump(f, skip, head);
    build::start(f, exit);
    give(f, exit, reg(total));
}

/// The arms of a loop that `vector` may take lose their branches, if it is to run.
pub fn arms_for_lanes(r: &mut Run) {
    lanes::add(&mut r.lanes, LaneOp::Each { op: BinOp::Or }, Width::W8);
    for walks in [false, true] {
        odd_numbers(&mut r.f, walks);
        assert!(selects(r.run(true, true)) > 0);
        odd_numbers(&mut r.f, walks);
        assert!(selects(r.run(true, false)) == 0);
    }
    r.lanes = lanes::NONE;
}
