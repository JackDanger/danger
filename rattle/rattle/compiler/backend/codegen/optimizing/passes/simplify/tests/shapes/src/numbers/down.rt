// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A quotient by 7, whose multiplier has 65 bits.
use crate::Run;
use crate::lines::{at, bin, give, load, local, open};
use machine::{Size, Width};
use mid::{BinOp, DivOp, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

/// Divides the product of two loaded numbers.
fn divides(f: &mut Func, w: Width) {
    let entry = open(f, 1);
    let (a, b, quotient) = (local(f), local(f), local(f));
    load(f, w, a, at(PLACE, 0));
    load(f, w, b, at(PLACE, 8));
    bin(f, BinOp::Mul, a, reg(a), reg(b));
    let line = Inst::Div {
        op: DivOp::Div,
        s: Size::S64,
        dst: quotient,
        lhs: reg(a),
        rhs: imm(7),
    };
    build::push(f, line);
    give(f, entry, reg(quotient));
}

fn differences(f: &Func) -> u32 {
    let mut count = 0;
    for k in 0..f.ninsts {
        count += matches!(f.insts[k], Inst::Bin { op: BinOp::Sub, .. }) as u32;
    }
    count
}

pub fn cases(r: &mut Run) {
    divides(&mut r.f, Width::W32);
    assert!(differences(r.simplified(false)) == 0);
    divides(&mut r.f, Width::W64);
    assert!(differences(r.simplified(false)) == 1);
}
