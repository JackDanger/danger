// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A comparison of three fields in turn, as threading leaves it, whose answer is asked at a join.

use crate::lines::{at, branch, done, jump, load, local, open, store, words};
use machine::Width;
use mid::{Cond, Func, Inst, Reg, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};

/// The parameters: the two values, and where the answer goes.
const A: Reg = Reg { id: 0 };

const B: Reg = Reg { id: 1 };

const OUT: Reg = Reg { id: 2 };

fn field(f: &mut Func, disp: i32) -> (Reg, Reg) {
    let (x, y) = (local(f), local(f));
    load(f, Width::W64, x, at(A, disp));
    load(f, Width::W64, y, at(B, disp));
    (x, y)
}

fn order(f: &mut Func, dst: Reg, x: Reg, y: Reg) {
    let test = words(Cond::Ult, x, reg(y));
    let (yes, no) = (imm(0), imm(2));
    build::push(f, Inst::Select { test, dst, yes, no });
}

fn flag(f: &mut Func, dst: Reg, test: Test) {
    build::push(f, Inst::Set { test, dst });
}

/// With `stores`, the join that asks also writes memory.
pub fn less(f: &mut Func, stores: bool) {
    let entry = open(f, 3);
    let (answer, is_less) = (local(f), local(f));
    let (first, second, third) = (build::label(f), build::label(f), build::label(f));
    let (asked, last) = (build::label(f), build::label(f));
    let (a, b) = field(f, 0);
    branch(f, entry, words(Cond::Ne, a, reg(b)), first, second);
    build::start(f, first);
    order(f, answer, a, b);
    jump(f, first, asked);
    build::start(f, second);
    let (c, d) = field(f, 8);
    order(f, answer, c, d);
    branch(f, second, words(Cond::Ne, c, reg(d)), asked, third);
    build::start(f, third);
    let (e, g) = field(f, 16);
    flag(f, is_less, words(Cond::Ult, e, reg(g)));
    jump(f, third, last);
    build::start(f, asked);
    flag(f, is_less, words(Cond::Eq, answer, imm(0)));
    if stores {
        store(f, Width::W64, at(OUT, 8), reg(a));
    }
    jump(f, asked, last);
    build::start(f, last);
    store(f, Width::W64, at(OUT, 0), reg(is_less));
    done(f, last);
}
