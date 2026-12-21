// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The distance between two bytes fits a byte, though each of its two differences may wrap.

use crate::Run;
use crate::lines::{at, bin, branch, branches, give, load, local, open, words};
use machine::Width;
use mid::{BinOp, Cond, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

/// Tests `if a cond b { b - a } else { a - b }` against 256.
fn distance(f: &mut Func, cond: Cond) {
    let entry = open(f, 1);
    let (a, b, dst) = (local(f), local(f), local(f));
    let (up, down) = (local(f), local(f));
    load(f, Width::W8, a, at(PLACE, 0));
    load(f, Width::W8, b, at(PLACE, 1));
    bin(f, BinOp::Sub, up, reg(b), reg(a));
    bin(f, BinOp::Sub, down, reg(a), reg(b));
    let (test, yes, no) = (words(cond, a, reg(b)), reg(up), reg(down));
    build::push(f, Inst::Select { test, dst, yes, no });
    let (inside, outside) = (build::label(f), build::label(f));
    branch(f, entry, words(Cond::Ult, dst, imm(256)), inside, outside);
    build::start(f, inside);
    let found = local(f);
    load(f, Width::W64, found, at(dst, 0));
    give(f, inside, reg(found));
    build::start(f, outside);
    give(f, outside, imm(0));
}

pub fn cases(r: &mut Run) {
    for (cond, left) in [(Cond::Ult, 0), (Cond::Ule, 0), (Cond::Ugt, 1)] {
        distance(&mut r.f, cond);
        assert!(branches(r.simplified(false)) == left);
    }
}
