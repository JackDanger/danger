// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The set bits of words of 32 bits are looked up in lanes, and those of 64 bits stay where a sum
//! of
//! 32 bits takes them.

use crate::Run;
use crate::lines::{bin, branch, give, jump, load, local, open, set, words};
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, LaneOp, Reg, UnOp, VectorOp};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};

/// Adds up the counts of an array's items, in 32 bits.
fn counted(f: &mut Func, w: Width, scale: Scale, s: Size) {
    let entry = open(f, 2);
    let (at, x, sum) = (local(f), local(f), local(f));
    let (turn, after) = (build::label(f), build::label(f));
    set(f, at, imm(0));
    set(f, sum, imm(0));
    jump(f, entry, turn);
    build::start(f, turn);
    let item = Addr {
        base: Base::Reg { reg: Reg { id: 0 } },
        index: Index::Scaled { reg: at, scale },
        disp: 0,
    };
    load(f, w, x, item);
    let (op, dst, src) = (UnOp::CountOnes, x, x);
    build::push(f, Inst::Un { op, s, dst, src });
    let add = Inst::Bin {
        op: BinOp::Add,
        s: Size::S32,
        dst: sum,
        lhs: reg(sum),
        rhs: reg(x),
    };
    build::push(f, add);
    bin(f, BinOp::Add, at, reg(at), imm(1));
    let more = words(Cond::Ult, at, reg(Reg { id: 1 }));
    branch(f, turn, more, turn, after);
    build::start(f, after);
    give(f, after, reg(sum));
}

fn looks_up(f: &Func) -> bool {
    (0..f.ninsts).any(|row| match f.insts[row] {
        Inst::Lanes { op, .. } => matches!(op, LaneOp::Lookup { .. }),
        _ => false,
    })
}

pub fn cases(r: &mut Run) {
    let before = r.lanes;
    for w in [Width::W8, Width::W16, Width::W32, Width::W64] {
        for op in [BinOp::Add, BinOp::And, BinOp::Or] {
            lanes::add(&mut r.lanes, LaneOp::Each { op }, w);
        }
        for op in [
            VectorOp::Shr,
            VectorOp::Narrow,
            VectorOp::MulAdd,
            VectorOp::MulAddBytes,
            VectorOp::SumAbs,
        ] {
            lanes::add(&mut r.lanes, LaneOp::Vector { op }, w);
        }
    }
    lanes::add(&mut r.lanes, LaneOp::Lookup { high: false }, Width::W8);
    counted(&mut r.f, Width::W32, Scale::X4, Size::S32);
    assert!(looks_up(r.run(false, true)));
    counted(&mut r.f, Width::W64, Scale::X8, Size::S64);
    assert!(!looks_up(r.run(false, true)));
    r.lanes = before;
}
