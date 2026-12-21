// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop that reads no memory and folds a function of its counter goes to lanes, unless each turn
//! waits for the last or takes several products of words.

use crate::Run;
use crate::lines::{bin, branch, give, jump, local, open, set, words};
use machine::Size;
use mid::{BinOp, Cond, Func, Inst, LaneOp, Operand, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

fn half(f: &mut Func, op: BinOp, dst: Reg, lhs: Reg, rhs: Operand) {
    let (s, lhs) = (Size::S32, reg(lhs));
    let line = Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
}

/// Takes the xor of the counter's squares, or of its products with what was found so far.
fn squares(f: &mut Func, chained: bool) {
    let entry = open(f, 1);
    let (at, x, found) = (local(f), local(f), local(f));
    let (turn, after) = (build::label(f), build::label(f));
    set(f, at, imm(0));
    set(f, found, imm(1));
    jump(f, entry, turn);
    build::start(f, turn);
    let other = if chained { found } else { at };
    half(f, BinOp::Mul, x, at, reg(other));
    half(f, BinOp::Xor, found, found, reg(x));
    bin(f, BinOp::Add, at, reg(at), imm(1));
    let more = words(Cond::Ult, at, reg(Reg { id: 0 }));
    branch(f, turn, more, turn, after);
    build::start(f, after);
    give(f, after, reg(found));
}

/// Takes the xor of the counter's words, each multiplied by the counter this many times.
fn powers(f: &mut Func, products: u32) {
    let entry = open(f, 1);
    let (at, x, found) = (local(f), local(f), local(f));
    let (turn, after) = (build::label(f), build::label(f));
    set(f, at, imm(0));
    set(f, found, imm(1));
    jump(f, entry, turn);
    build::start(f, turn);
    set(f, x, reg(at));
    for _ in 0..products {
        bin(f, BinOp::Mul, x, reg(x), reg(at));
    }
    bin(f, BinOp::Xor, found, reg(found), reg(x));
    bin(f, BinOp::Add, at, reg(at), imm(1));
    let more = words(Cond::Ult, at, reg(Reg { id: 0 }));
    branch(f, turn, more, turn, after);
    build::start(f, after);
    give(f, after, reg(found));
}

fn multiplies(f: &Func) -> bool {
    (0..f.ninsts).any(|row| match f.insts[row] {
        Inst::Lanes { op, .. } => matches!(op, LaneOp::Each { op: BinOp::Mul }),
        _ => false,
    })
}

pub fn cases(r: &mut Run) {
    let before = r.lanes;
    r.lanes.widths = [u64::MAX; 8];
    squares(&mut r.f, false);
    assert!(multiplies(r.run(false, true)));
    squares(&mut r.f, true);
    assert!(!multiplies(r.run(false, true)));
    for (products, is_wide) in [(1, true), (2, false)] {
        powers(&mut r.f, products);
        assert!(multiplies(r.run(false, true)) == is_wide);
    }
    r.lanes = before;
}
