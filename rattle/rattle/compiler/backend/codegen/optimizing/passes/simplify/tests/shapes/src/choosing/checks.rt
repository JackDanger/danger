// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that an earlier test, a mask or a complement decides or makes cheaper.

use crate::Run;
use crate::lines::{at, bin, branch, branches, done, local, open, store, tests_of, words};
use ids::Label;
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Reg, Term, Test, UnOp};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const A: Reg = Reg { id: 1 };

const B: Reg = Reg { id: 2 };

const LEN: Reg = Reg { id: 3 };

/// Goes on in a new block where the test holds, and else ends the program.
fn insist(f: &mut Func, from: Label, test: Test) -> Label {
    let (holds, fails) = (build::label(f), build::label(f));
    branch(f, from, test, holds, fails);
    build::start(f, fails);
    store(f, Width::W64, at(PLACE, 8), imm(fails.id as u64));
    build::end(f, fails, Term::Stuck);
    build::start(f, holds);
    holds
}

fn finish(f: &mut Func, last: Label, value: Reg) {
    store(f, Width::W64, at(PLACE, 0), reg(value));
    done(f, last);
}

/// `n <= !a`, as a checked sum asks.
fn room_for(f: &mut Func, n: u64) {
    let entry = open(f, 4);
    let dst = local(f);
    let (op, s, src) = (UnOp::Not, Size::S64, A);
    build::push(f, Inst::Un { op, s, dst, src });
    let last = insist(f, entry, words(Cond::Uge, dst, imm(n)));
    finish(f, last, A);
}

fn complements(r: &mut Run) {
    room_for(&mut r.f, 5);
    assert!(tests_of(r.simplified(false), !5).0 == 1);
}

/// `a & (len - less) < len`, past a test that `b < len`.
fn masked(f: &mut Func, less: u64) {
    let entry = open(f, 4);
    let (mask, index) = (local(f), local(f));
    bin(f, BinOp::Sub, mask, reg(LEN), imm(less));
    let some = insist(f, entry, words(Cond::Ult, B, reg(LEN)));
    bin(f, BinOp::And, index, reg(A), reg(mask));
    let last = insist(f, some, words(Cond::Ult, index, reg(LEN)));
    finish(f, last, index);
}

/// One less than a length that is not 0 does not wrap, and two less may.
fn masks(r: &mut Run) {
    masked(&mut r.f, 1);
    assert!(branches(r.simplified(false)) == 1);
    masked(&mut r.f, 2);
    assert!(branches(r.simplified(false)) == 2);
}

/// `a < most`, past tests that `a + 1` does not wrap and is at most 100.
fn below_sum(f: &mut Func, most: u64) {
    let entry = open(f, 4);
    let next = local(f);
    let fits = insist(f, entry, words(Cond::Ult, A, imm(u64::MAX)));
    bin(f, BinOp::Add, next, reg(A), imm(1));
    let small = insist(f, fits, words(Cond::Ule, next, imm(100)));
    let last = insist(f, small, words(Cond::Ult, A, imm(most)));
    finish(f, last, next);
}

fn terms(r: &mut Run) {
    below_sum(&mut r.f, 100);
    assert!(branches(r.simplified(false)) == 2);
    below_sum(&mut r.f, 99);
    assert!(branches(r.simplified(false)) == 3);
}

pub fn cases(r: &mut Run) {
    complements(r);
    masks(r);
    terms(r);
}
