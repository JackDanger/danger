// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The order of two texts, which one of two loops finds, and what a turn makes of it.

use crate::Run;
use crate::lines::{at, bin, branch, give, jump, load, local, open, selects, set, store, words};
use ids::Label;
use machine::Width;
use mid::{BinOp, Cond, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const ITEMS: Reg = Reg { id: 0 };

const KEY: Reg = Reg { id: 1 };

const LEN: Reg = Reg { id: 2 };

/// From `head` on, steps past equal items, and sets `order` to 1 or -1 at the first that differ.
fn scan(f: &mut Func, head: Label, w: Width, text: Reg, order: Reg, known: Label) {
    let (other, a, b, up, down) = (local(f), local(f), local(f), local(f), local(f));
    let (turn, next, differ) = (build::label(f), build::label(f), build::label(f));
    build::start(f, head);
    set(f, other, reg(KEY));
    jump(f, head, turn);
    build::start(f, turn);
    load(f, w, a, at(text, 0));
    load(f, w, b, at(other, 0));
    branch(f, turn, words(Cond::Ne, a, reg(b)), differ, next);
    build::start(f, next);
    bin(f, BinOp::Add, text, reg(text), imm(4));
    bin(f, BinOp::Add, other, reg(other), imm(4));
    jump(f, next, turn);
    build::start(f, differ);
    for (dst, low, high) in [(up, b, a), (down, a, b)] {
        let test = words(Cond::Ult, low, reg(high));
        build::push(f, Inst::Set { test, dst });
    }
    bin(f, BinOp::Sub, order, reg(up), reg(down));
    jump(f, differ, known);
}

/// Each turn counts the lesser texts, or goes on from the lesser one as a search does. The stores
/// make the join too long to copy.
fn turns(f: &mut Func, searches: bool) {
    let entry = open(f, 3);
    let (place, kept, text, order, flag) = (local(f), local(f), local(f), local(f), local(f));
    let (head, narrow, wide) = (build::label(f), build::label(f), build::label(f));
    let (known, less, more) = (build::label(f), build::label(f), build::label(f));
    let (join, exit) = (build::label(f), build::label(f));
    set(f, place, reg(ITEMS));
    set(f, kept, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    bin(f, BinOp::Shl, flag, reg(kept), imm(5));
    bin(f, BinOp::Add, flag, reg(flag), reg(place));
    load(
        f,
        Width::W64,
        text,
        at(if searches { flag } else { place }, 0),
    );
    branch(f, head, words(Cond::Ult, text, reg(LEN)), narrow, wide);
    scan(f, narrow, Width::W8, text, order, known);
    scan(f, wide, Width::W32, text, order, known);
    build::start(f, known);
    branch(f, known, words(Cond::Slt, order, imm(0)), less, more);
    for (block, number, found) in [(less, 1, place), (more, 0, kept)] {
        build::start(f, block);
        set(f, flag, if searches { reg(found) } else { imm(number) });
        jump(f, block, join);
    }
    build::start(f, join);
    if searches {
        set(f, kept, reg(flag));
    } else {
        bin(f, BinOp::Add, kept, reg(kept), reg(flag));
    }
    for disp in [0, 16, 32, 48, 64, 80] {
        store(f, Width::W64, at(KEY, disp), reg(kept));
    }
    bin(f, BinOp::Add, place, reg(place), imm(8));
    branch(f, join, words(Cond::Ult, place, reg(LEN)), head, exit);
    build::start(f, exit);
    give(f, exit, reg(kept));
}

/// How many differences and flags there are.
fn orders(f: &Func) -> (u32, u32) {
    let mut counts = (0, 0);
    for k in 0..f.ninsts {
        match f.insts[k] {
            Inst::Bin { op: BinOp::Sub, .. } => counts.0 += 1,
            Inst::Set { .. } => counts.1 += 1,
            _ => {}
        }
    }
    counts
}

/// No order is made. A count takes flags, and a search keeps its branches.
pub fn cases(r: &mut Run) {
    for searches in [false, true] {
        turns(&mut r.f, searches);
        let f = r.simplified(false);
        let (differences, flags) = orders(f);
        assert!(differences == 0 && selects(f) == 0 && (flags == 0) == searches);
    }
}
