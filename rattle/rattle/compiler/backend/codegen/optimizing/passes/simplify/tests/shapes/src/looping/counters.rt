// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Counters of 32 bits that the loop's test keeps from wrapping.

use crate::Run;
use crate::lines::{at, bin, branch, give, jump, load, local, open, set};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Reg, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

/// Adds up a counter that goes from `start` in steps of `by` while it stands to the bound as `cond` says.
fn counting(f: &mut Func, cond: Cond, start: u64, by: u64) {
    let entry = open(f, 2);
    let (i, sum, word) = (local(f), local(f), local(f));
    let (head, body, exit) = (build::label(f), build::label(f), build::label(f));
    set(f, i, imm(start));
    set(f, sum, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    let test = Test::Int {
        cond,
        w: Width::W32,
        lhs: reg(i),
        rhs: reg(END),
    };
    branch(f, head, test, body, exit);
    build::start(f, body);
    load(f, Width::W64, word, at(PLACE, 0));
    bin(f, BinOp::Mul, sum, reg(sum), reg(word));
    bin(f, BinOp::Xor, sum, reg(sum), reg(i));
    let step = Inst::Bin {
        op: BinOp::Add,
        s: Size::S32,
        dst: i,
        lhs: reg(i),
        rhs: imm(by),
    };
    build::push(f, step);
    jump(f, body, head);
    build::start(f, exit);
    give(f, exit, reg(sum));
}

fn adds_narrow(f: &Func) -> bool {
    for k in 0..f.ninsts {
        if let Inst::Bin {
            op: BinOp::Add,
            s: Size::S32,
            ..
        } = f.insts[k]
        {
            return true;
        }
    }
    false
}

/// One that may reach the greatest number wraps, and one that starts below 0 changes its sign.
pub fn widened(r: &mut Run) {
    let cases = [
        (Cond::Ult, 0, 1, false),
        (Cond::Slt, 5, 1, false),
        (Cond::Ule, 0, 1, true),
        (Cond::Ne, 0, 1, true),
        (Cond::Sle, 0, 1, true),
        (Cond::Slt, 0xffff_fff0, 1, true),
        (Cond::Slt, 0, 4, true),
        (Cond::Ult, 0, 4, true),
    ];
    for (cond, start, by, stays) in cases {
        counting(&mut r.f, cond, start, by);
        assert!(adds_narrow(r.simplified(false)) == stays);
    }
}
