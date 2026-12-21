// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A flag that is raised and put back leaves no store, unless a load between may see it.

use crate::Run;
use crate::lines::{at, bin, branch, give, jump, load, local, open, set, store, stores, words};
use machine::Width;
use mid::{Addr, BinOp, Cond, Func, Reg, Term};
use mid_func::build;
use mid_func::operand::{imm, reg};

const CELL: Reg = Reg { id: 0 };

const OTHER: Reg = Reg { id: 1 };

/// The test after the flag is back is threaded, which takes a second round.
fn borrows(f: &mut Func, read: Addr) {
    let entry = open(f, 2);
    let (free, join) = (build::label(f), build::label(f));
    let (held, trap) = (build::label(f), build::label(f));
    let (flag, more, taken, seen) = (local(f), local(f), local(f), local(f));
    load(f, Width::W64, flag, at(CELL, 0));
    set(f, taken, imm(1));
    set(f, seen, imm(0));
    branch(f, entry, words(Cond::Ult, flag, imm(100)), free, join);
    build::start(f, free);
    bin(f, BinOp::Add, more, reg(flag), imm(1));
    store(f, Width::W64, at(CELL, 0), reg(more));
    load(f, Width::W64, seen, read);
    store(f, Width::W64, at(CELL, 0), reg(flag));
    set(f, taken, imm(0));
    jump(f, free, join);
    build::start(f, join);
    branch(f, join, words(Cond::Ult, taken, imm(1)), held, trap);
    build::start(f, held);
    give(f, held, reg(seen));
    build::start(f, trap);
    build::end(f, trap, Term::Stuck);
}

pub fn cases(r: &mut Run) {
    borrows(&mut r.f, at(CELL, 8));
    assert!(stores(r.simplified(false), Width::W64) == 0);
    borrows(&mut r.f, at(OTHER, 0));
    assert!(stores(r.simplified(false), Width::W64) == 2);
}
