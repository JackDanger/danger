// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A select's test bounds its arms, so a minimum needs no test of the bound that it keeps.

use crate::Run;
use crate::lines::{at, branch, branches, give, load, local, open, words};
use machine::Width;
use mid::{Cond, Func, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

/// Tests `if x < 63 { x } else { other }` against 64.
fn clamped(f: &mut Func, other: u64) {
    let entry = open(f, 1);
    let (x, dst) = (local(f), local(f));
    load(f, Width::W64, x, at(PLACE, 0));
    let (test, yes, no) = (words(Cond::Ult, x, imm(63)), reg(x), imm(other));
    build::push(f, Inst::Select { test, dst, yes, no });
    let (inside, outside) = (build::label(f), build::label(f));
    branch(f, entry, words(Cond::Ult, dst, imm(64)), inside, outside);
    build::start(f, inside);
    let found = local(f);
    load(f, Width::W64, found, at(dst, 0));
    give(f, inside, reg(found));
    build::start(f, outside);
    give(f, outside, imm(0));
}

pub fn cases(r: &mut Run) {
    clamped(&mut r.f, 63);
    assert!(branches(r.simplified(false)) == 0);
    clamped(&mut r.f, 64);
    assert!(branches(r.simplified(false)) == 1);
}
