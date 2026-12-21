// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Half of the sum of two bytes stays in lanes of bytes, and a quarter of it does not.

use crate::Run;
use crate::lines::{bin, branch, done, jump, load, local, open, set, store, words};
use machine::{Scale, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, LaneOp, Reg, VectorOp};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};

fn byte(array: u32, at: Reg) -> Addr {
    let (reg, scale) = (at, Scale::X1);
    Addr {
        base: Base::Reg {
            reg: Reg { id: array },
        },
        index: Index::Scaled { reg, scale },
        disp: 0,
    }
}

/// Stores `(x + y + more) >> by` for the bytes of two arrays.
fn averaged(f: &mut Func, more: u64, by: u64) {
    let entry = open(f, 4);
    let (at, x, y) = (local(f), local(f), local(f));
    let (turn, after) = (build::label(f), build::label(f));
    set(f, at, imm(0));
    jump(f, entry, turn);
    build::start(f, turn);
    load(f, Width::W8, x, byte(0, at));
    load(f, Width::W8, y, byte(1, at));
    bin(f, BinOp::Add, x, reg(x), reg(y));
    bin(f, BinOp::Add, x, reg(x), imm(more));
    bin(f, BinOp::Shr, x, reg(x), imm(by));
    store(f, Width::W8, byte(2, at), reg(x));
    bin(f, BinOp::Add, at, reg(at), imm(1));
    branch(
        f,
        turn,
        words(Cond::Ult, at, reg(Reg { id: 3 })),
        turn,
        after,
    );
    build::start(f, after);
    done(f, after);
}

fn works_on(f: &Func, wanted: BinOp) -> bool {
    (0..f.ninsts).any(|row| match f.insts[row] {
        Inst::Lanes { op, .. } => lanes::same(op, LaneOp::Each { op: wanted }),
        _ => false,
    })
}

/// The machine has no way to widen bytes.
pub fn cases(r: &mut Run) {
    let before = r.lanes;
    for op in [BinOp::Add, BinOp::Sub, BinOp::And, BinOp::Or, BinOp::Xor] {
        lanes::add(&mut r.lanes, LaneOp::Each { op }, Width::W8);
    }
    let op = VectorOp::Shr;
    lanes::add(&mut r.lanes, LaneOp::Vector { op }, Width::W16);
    averaged(&mut r.f, 0, 1);
    assert!(works_on(r.run(false, true), BinOp::Add));
    averaged(&mut r.f, 1, 1);
    assert!(works_on(r.run(false, true), BinOp::Sub));
    averaged(&mut r.f, 0, 2);
    assert!(!works_on(r.run(false, true), BinOp::Xor));
    r.lanes = before;
}
