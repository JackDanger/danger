// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two tests of a signed number as one, and a value held to two bounds and then tested.

use crate::lines::{at, bin, branch, jump, load, local, open, set, store, words};
use ids::Label;
use machine::Width;
use mid::{BinOp, Cond, Func, Inst, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};

const VALUE: Reg = Reg { id: 0 };

const PLACE: Reg = Reg { id: 1 };

fn signed(cond: Cond, value: Reg, rhs: u64) -> Test {
    let (w, lhs, rhs) = (Width::W32, reg(value), imm(rhs));
    Test::Int { cond, w, lhs, rhs }
}

/// Stores the number and returns.
fn leave(f: &mut Func, from: Label, number: u64) {
    store(f, Width::W64, at(PLACE, 0), imm(number));
    let values = support::run::from(0, 0);
    build::end(f, from, Term::Return { values });
}

/// `low <= x && x < 8`, of a number of 32 bits.
pub fn between(f: &mut Func, low: u64) {
    let entry = open(f, 2);
    let x = local(f);
    let (second, inside, outside) = (build::label(f), build::label(f), build::label(f));
    load(f, Width::W32, x, at(PLACE, 8));
    branch(f, entry, signed(Cond::Sge, x, low), second, outside);
    build::start(f, second);
    branch(f, second, signed(Cond::Slt, x, 8), inside, outside);
    build::start(f, inside);
    leave(f, inside, 1);
    build::start(f, outside);
    leave(f, outside, 2);
}

/// `low <= x && x <= high`, of a number of 32 bits, as a flag that a branch reads. The way out has
/// a test of its own. With `high_first` the tests change places.
pub fn span(f: &mut Func, low: u64, high: u64, high_first: bool) {
    let entry = open(f, 2);
    let (x, flag) = (local(f), local(f));
    let (second, under, merge) = (build::label(f), build::label(f), build::label(f));
    let (inside, outside, zero, other) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    let (lower, upper) = (signed(Cond::Uge, x, low), signed(Cond::Ule, x, high));
    let (one, two) = if high_first {
        (upper, lower)
    } else {
        (lower, upper)
    };
    load(f, Width::W32, x, at(PLACE, 8));
    branch(f, entry, one, second, under);
    build::start(f, second);
    build::push(
        f,
        Inst::Set {
            test: two,
            dst: flag,
        },
    );
    jump(f, second, merge);
    build::start(f, under);
    set(f, flag, imm(0));
    jump(f, under, merge);
    build::start(f, merge);
    branch(f, merge, words(Cond::Ne, flag, imm(0)), inside, outside);
    build::start(f, inside);
    leave(f, inside, 1);
    build::start(f, outside);
    branch(f, outside, signed(Cond::Eq, x, 300), zero, other);
    build::start(f, zero);
    leave(f, zero, 2);
    build::start(f, other);
    leave(f, other, 3);
}

/// A loop that holds each number that it loads to `low ..= 100` and then tests its sign.
pub fn clamped(f: &mut Func, low_bound: u64) {
    let entry = open(f, 2);
    let (count, x, held) = (local(f), local(f), local(f));
    let (head, low, high, under, over, plain) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    let (merge, negative, positive, latch, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, count, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W32, x, at(PLACE, 0));
    jump(f, head, low);
    build::start(f, low);
    branch(f, low, signed(Cond::Slt, x, low_bound), under, high);
    build::start(f, under);
    set(f, held, imm(low_bound));
    jump(f, under, merge);
    build::start(f, high);
    branch(f, high, signed(Cond::Sgt, x, 100), over, plain);
    build::start(f, over);
    set(f, held, imm(100));
    jump(f, over, merge);
    build::start(f, plain);
    set(f, held, reg(x));
    jump(f, plain, merge);
    build::start(f, merge);
    branch(f, merge, signed(Cond::Slt, held, 0), negative, positive);
    build::start(f, negative);
    store(f, Width::W64, at(PLACE, 8), imm(1));
    jump(f, negative, latch);
    build::start(f, positive);
    store(f, Width::W64, at(PLACE, 8), reg(held));
    jump(f, positive, latch);
    build::start(f, latch);
    bin(f, BinOp::Add, count, reg(count), imm(1));
    branch(f, latch, words(Cond::Ult, count, reg(VALUE)), head, exit);
    build::start(f, exit);
    let values = support::run::from(0, 0);
    build::end(f, exit, Term::Return { values });
}

/// How `scaled` differs from `abs`.
#[derive(Clone, Copy, PartialEq)]
pub enum Form {
    Abs,
    /// The arm that negates is the one where the test fails.
    Turned,
    /// The arm takes the number from 1.
    FromOne,
    /// Both tests compare the number with 5.
    OtherBound,
    /// The number is computed from two registers, and not loaded.
    Computed,
    /// The second test is of the magnitude.
    TestsResult,
}

/// Takes a magnitude, works on it, and gives it the number's sign again.
pub fn scaled(f: &mut Func, form: Form) {
    let entry = open(f, 2);
    let (x, held, work, result) = (local(f), local(f), local(f), local(f));
    let (negative, plain, merge) = (build::label(f), build::label(f), build::label(f));
    let (minus, plus, exit) = (build::label(f), build::label(f), build::label(f));
    if form == Form::Computed {
        bin(f, BinOp::Xor, x, reg(VALUE), reg(PLACE));
    } else {
        load(f, Width::W64, x, at(PLACE, 8));
    }
    let bound = imm(if form == Form::OtherBound { 5 } else { 0 });
    if form == Form::Turned {
        branch(f, entry, words(Cond::Sge, x, bound), plain, negative);
    } else {
        branch(f, entry, words(Cond::Slt, x, bound), negative, plain);
    }
    build::start(f, negative);
    let from = if form == Form::FromOne { 1 } else { 0 };
    bin(f, BinOp::Sub, held, imm(from), reg(x));
    jump(f, negative, merge);
    build::start(f, plain);
    set(f, held, reg(x));
    jump(f, plain, merge);
    build::start(f, merge);
    set(f, work, reg(held));
    for _ in 0..4 {
        bin(f, BinOp::Mul, work, reg(work), reg(VALUE));
    }
    let tested = if form == Form::TestsResult { held } else { x };
    branch(f, merge, words(Cond::Slt, tested, bound), minus, plus);
    build::start(f, minus);
    bin(f, BinOp::Sub, result, imm(0), reg(work));
    jump(f, minus, exit);
    build::start(f, plus);
    set(f, result, reg(work));
    jump(f, plus, exit);
    build::start(f, exit);
    store(f, Width::W64, at(PLACE, 0), reg(result));
    let values = support::run::from(0, 0);
    build::end(f, exit, Term::Return { values });
}
