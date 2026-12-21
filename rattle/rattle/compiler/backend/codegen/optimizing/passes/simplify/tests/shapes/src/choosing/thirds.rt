// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A difference of two flags, tested against a number.

use crate::Run;
use crate::lines::{bin, branch, branches, give, local, open, words};
use mid::{BinOp, Cond, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const A: Reg = Reg { id: 0 };

const B: Reg = Reg { id: 1 };

/// Where `known` holds of the two words, tests their ordering against `n`.
fn ordered(f: &mut Func, known: Cond, asked: Cond, n: u64) {
    let entry = open(f, 2);
    let (inside, yes, no) = (build::label(f), build::label(f), build::label(f));
    let (above, below, order) = (local(f), local(f), local(f));
    branch(f, entry, words(known, A, reg(B)), inside, no);
    build::start(f, inside);
    let test = words(Cond::Ult, B, reg(A));
    build::push(f, Inst::Set { test, dst: above });
    let test = words(Cond::Ult, A, reg(B));
    build::push(f, Inst::Set { test, dst: below });
    bin(f, BinOp::Sub, order, reg(above), reg(below));
    branch(f, inside, words(asked, order, imm(n)), yes, no);
    build::start(f, yes);
    give(f, yes, reg(A));
    build::start(f, no);
    give(f, no, reg(B));
}

pub fn cases(r: &mut Run) {
    ordered(&mut r.f, Cond::Ne, Cond::Eq, 0);
    assert!(branches(r.simplified(false)) == 0);
    ordered(&mut r.f, Cond::Ugt, Cond::Slt, 0);
    assert!(branches(r.simplified(false)) == 0);
    ordered(&mut r.f, Cond::Ult, Cond::Slt, 0);
    assert!(branches(r.simplified(false)) == 1);
}
