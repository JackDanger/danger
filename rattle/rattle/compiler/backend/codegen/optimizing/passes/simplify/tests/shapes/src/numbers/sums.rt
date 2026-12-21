// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A choice between two sums with a term in common, and a sum that does not wrap.

use crate::lines::{at, bin, branch, give, jump, load, local, open, set, words};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg, same};

const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Round {
    /// Each side adds to the sum.
    Both,
    /// One side is the sum.
    One,
    /// The test reads the sum.
    Tested,
    /// One side is the sum, and the other the next number.
    Count,
}

/// A loop that adds a loaded word, or else 7 or nothing.
pub fn in_loop(f: &mut Func, how: Round) {
    let entry = open(f, 2);
    let (p, sum, x, more, other) = (local(f), local(f), local(f), local(f), local(f));
    let (round, after) = (build::label(f), build::label(f));
    set(f, p, reg(PLACE));
    set(f, sum, imm(0));
    jump(f, entry, round);
    build::start(f, round);
    load(f, Width::W64, x, at(p, 0));
    let term = if how == Round::Count { imm(1) } else { reg(x) };
    bin(f, BinOp::Add, more, reg(sum), term);
    match how {
        Round::One | Round::Count => set(f, other, reg(sum)),
        Round::Both | Round::Tested => bin(f, BinOp::Add, other, reg(sum), imm(7)),
    }
    let test = match how {
        Round::Tested => words(Cond::Ult, sum, imm(100)),
        Round::Both | Round::One | Round::Count => words(Cond::Ult, x, imm(100)),
    };
    let (yes, no) = (reg(other), reg(more));
    let dst = sum;
    build::push(f, Inst::Select { test, dst, yes, no });
    bin(f, BinOp::Add, p, reg(p), imm(8));
    branch(f, round, words(Cond::Ult, p, reg(END)), round, after);
    build::start(f, after);
    give(f, after, reg(sum));
}

/// A test of whether `x + 1` lies below `x`, after what lowering tells of the sum, if `told`.
pub fn wrapped(f: &mut Func, told: bool) {
    let entry = open(f, 1);
    let (next, flag, kept) = (local(f), local(f), local(f));
    let (below, above) = (build::label(f), build::label(f));
    bin(f, BinOp::Add, next, reg(PLACE), imm(1));
    if told {
        let test = words(Cond::Uge, next, reg(PLACE));
        build::push(f, Inst::Set { test, dst: flag });
        build::push(
            f,
            Inst::AssumeIs {
                dst: kept,
                src: flag,
                bits: 1,
            },
        );
    }
    branch(f, entry, words(Cond::Ult, next, reg(PLACE)), below, above);
    build::start(f, below);
    give(f, below, imm(7));
    build::start(f, above);
    give(f, above, reg(next));
}

/// Whether an operation on words reads what a select gave.
pub fn adds_choice(f: &Func) -> bool {
    let mut chosen = None;
    for k in 0..f.ninsts {
        match f.insts[k] {
            Inst::Select { dst, .. } => chosen = Some(dst),
            Inst::Bin { lhs, rhs, .. } => {
                if let Some(dst) = chosen {
                    if same(lhs, reg(dst)) || same(rhs, reg(dst)) {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }
    false
}

/// A loaded word of that width, or its low 32 bits plus 1.
pub fn counted(f: &mut Func, w: Width) {
    let entry = open(f, 2);
    let (n, next, dst) = (local(f), local(f), local(f));
    load(f, w, n, at(PLACE, 0));
    let step = Inst::Bin {
        op: BinOp::Add,
        s: Size::S32,
        dst: next,
        lhs: reg(n),
        rhs: imm(1),
    };
    build::push(f, step);
    let test = words(Cond::Ult, END, imm(100));
    let (yes, no) = (reg(next), reg(n));
    build::push(f, Inst::Select { test, dst, yes, no });
    give(f, entry, reg(dst));
}
