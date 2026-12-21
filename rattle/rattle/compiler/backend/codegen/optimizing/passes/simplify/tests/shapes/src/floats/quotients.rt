// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Quotients that are added up in order go two by two, unless each waits for the sum so far.

use crate::Run;
use crate::floats::{PLACE, loaded};
use crate::lines::{bin, branch, give, jump, local, open, set, words};
use ids::Class;
use machine::{Float, Width};
use mid::{BinOp, Cond, FloatOp, Func, Inst, LaneOp, Reg};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};

const TURNS: Reg = Reg { id: 1 };

fn apply(f: &mut Func, op: FloatOp, dst: Reg, lhs: Reg, rhs: Reg) {
    let line = Inst::FloatBin {
        op,
        f: Float::F64,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
}

fn quotients(f: &mut Func, chained: bool) {
    let entry = open(f, 2);
    let (turn, after) = (build::label(f), build::label(f));
    let (one, sum) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    let (count, part) = (local(f), build::fresh(f, Class::Float));
    set(f, count, imm(0));
    set(f, one, imm(f64::to_bits(1.0)));
    set(f, sum, imm(f64::to_bits(1.0)));
    jump(f, entry, turn);
    build::start(f, turn);
    let item = loaded(f, 0);
    apply(f, FloatOp::Div, part, if chained { sum } else { one }, item);
    apply(f, FloatOp::Add, sum, sum, part);
    bin(f, BinOp::Add, PLACE, reg(PLACE), imm(8));
    bin(f, BinOp::Add, count, reg(count), imm(1));
    branch(f, turn, words(Cond::Ult, count, reg(TURNS)), turn, after);
    build::start(f, after);
    give(f, after, reg(sum));
}

/// How many lines on lanes write the high word of a register.
fn paired(f: &Func) -> u32 {
    let mut count = 0;
    for row in 0..f.ninsts {
        if let Inst::Lanes { dst, .. } = f.insts[row] {
            count += (f.classes[dst.id as usize] == Class::High) as u32;
        }
    }
    count
}

pub fn cases(r: &mut Run) {
    let before = r.lanes;
    let op = FloatOp::Div;
    lanes::add(&mut r.lanes, LaneOp::Float { op }, Width::W64);
    quotients(&mut r.f, false);
    assert!(paired(r.simplified(true)) == 2);
    quotients(&mut r.f, true);
    assert!(paired(r.simplified(true)) == 0);
    r.lanes = before;
}
