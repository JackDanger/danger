// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two tests of one pair in a row, and small rules on flags and joins.

use crate::Run;
use crate::lines::{at, bin, branch, give, jump, load, local, open, selects, set, words};
use ids::{Class, FnId};
use machine::{Float, Width};
use mid::{BinOp, Cond, FloatCond, Func, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use support::run;

const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

#[derive(Clone, Copy, PartialEq)]
enum Pair {
    Words,
    /// The second test is of another word.
    Others,
    Floats,
}

fn below(pair: Pair, lhs: Reg, rhs: Reg, cond: FloatCond) -> Test {
    if pair == Pair::Floats {
        let f = Float::F64;
        Test::Float { cond, f, lhs, rhs }
    } else {
        words(Cond::Ult, lhs, reg(rhs))
    }
}

/// Mixes 5 into a sum where one word is below the next, and 9 where it is above. A tie of words
/// mixes in a third word, and floats with no order stop the run.
fn compares(f: &mut Func, pair: Pair) {
    let entry = open(f, 2);
    let class = if pair == Pair::Floats {
        Class::Float
    } else {
        Class::Int
    };
    let (x, y) = (build::fresh(f, class), build::fresh(f, class));
    let (place, sum, term) = (local(f), local(f), local(f));
    let (head, second, less) = (build::label(f), build::label(f), build::label(f));
    let (more, tie, join) = (build::label(f), build::label(f), build::label(f));
    let exit = build::label(f);
    set(f, place, reg(PLACE));
    set(f, sum, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W64, x, at(place, 0));
    load(f, Width::W64, y, at(place, 8));
    branch(f, head, below(pair, x, y, FloatCond::Lt), less, second);
    build::start(f, second);
    let other = if pair == Pair::Others { sum } else { x };
    branch(f, second, below(pair, y, other, FloatCond::Le), more, tie);
    for (block, number) in [(less, 5), (more, 9)] {
        build::start(f, block);
        set(f, term, imm(number));
        jump(f, block, join);
    }
    build::start(f, tie);
    if pair == Pair::Floats {
        let call = Inst::Call {
            callee: FnId { id: 1 },
            args: run::EMPTY,
            results: run::EMPTY,
        };
        build::push(f, call);
        build::end(f, tie, Term::Stuck);
    } else {
        load(f, Width::W64, term, at(place, 16));
        jump(f, tie, join);
    }
    build::start(f, join);
    bin(f, BinOp::Mul, sum, reg(sum), imm(31));
    bin(f, BinOp::Xor, sum, reg(sum), reg(term));
    bin(f, BinOp::Add, place, reg(place), imm(24));
    load(f, Width::W8, term, at(place, 0));
    branch(f, join, words(Cond::Ne, term, imm(0)), head, exit);
    build::start(f, exit);
    give(f, exit, reg(sum));
}

/// The flag of a test, or a loaded byte, with its low bit flipped.
fn flipped(f: &mut Func, is_flag: bool) {
    let entry = open(f, 2);
    let flag = local(f);
    if is_flag {
        let test = words(Cond::Ult, PLACE, reg(END));
        build::push(f, Inst::Set { test, dst: flag });
    } else {
        load(f, Width::W8, flag, at(PLACE, 0));
    }
    bin(f, BinOp::Xor, flag, reg(flag), imm(1));
    give(f, entry, reg(flag));
}

fn flips(f: &Func) -> bool {
    for k in 0..f.ninsts {
        if let Inst::Bin {
            op: BinOp::Xor,
            rhs: Operand::Imm { bits: 1 },
            ..
        } = f.insts[k]
        {
            return true;
        }
    }
    false
}

pub fn all(r: &mut Run) {
    for pair in [Pair::Words, Pair::Others, Pair::Floats] {
        compares(&mut r.f, pair);
        assert!((selects(r.simplified(false)) == 0) == (pair == Pair::Others));
    }
    for is_flag in [true, false] {
        flipped(&mut r.f, is_flag);
        assert!(flips(r.simplified(false)) != is_flag);
    }
}
