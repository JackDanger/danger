// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a quotient leaves is below the divisor.
use crate::Run;
use crate::lines::{bin, branch, branches, give, local, open, selects, words};
use machine::Size;
use mid::{BinOp, Cond, DivOp, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const WHOLE: Reg = Reg { id: 0 };

/// Asks whether `whole - whole / 400 * by` is below 400.
fn left(f: &mut Func, by: u64) {
    let entry = open(f, 1);
    let (quotient, rest) = (local(f), local(f));
    let line = Inst::Div {
        op: DivOp::Div,
        s: Size::S64,
        dst: quotient,
        lhs: reg(WHOLE),
        rhs: imm(400),
    };
    build::push(f, line);
    bin(f, BinOp::Mul, rest, reg(quotient), imm(by));
    bin(f, BinOp::Sub, rest, reg(WHOLE), reg(rest));
    let (below, above) = (build::label(f), build::label(f));
    branch(f, entry, words(Cond::Ult, rest, imm(400)), below, above);
    build::start(f, below);
    give(f, below, reg(rest));
    build::start(f, above);
    give(f, above, reg(WHOLE));
}

pub fn cases(r: &mut Run) {
    for (by, tests) in [(400, false), (399, true)] {
        left(&mut r.f, by);
        let f = r.simplified(false);
        assert!((branches(f) + selects(f) > 0) == tests);
    }
}
