// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Comparisons that test for less, then for greater, then for equal, and what reads their answers.

use crate::Run;
use crate::lines::{at, bin, branch, branches, give, jump, load, local, open, set, store, words};
use ids::{Class, Label};
use machine::{Float, Width};
use mid::{BinOp, Cond, FloatCond, Func, Reg, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

/// A loop that adds up what its body picks. Gives the body, its end and the register to set.
#[derive(Clone, Copy)]
struct Summing {
    body: Label,
    latch: Label,
    picked: Reg,
}

fn summing(f: &mut Func) -> Summing {
    let entry = open(f, 2);
    let (i, sum, picked) = (local(f), local(f), local(f));
    let (head, body, latch, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, i, imm(0));
    set(f, sum, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, i, reg(END)), body, exit);
    build::start(f, latch);
    bin(f, BinOp::Xor, sum, reg(sum), reg(picked));
    store(f, Width::W64, at(PLACE, 0), reg(sum));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    jump(f, latch, head);
    build::start(f, exit);
    give(f, exit, reg(sum));
    build::start(f, body);
    Summing {
        body,
        latch,
        picked,
    }
}

fn loaded(f: &mut Func, class: Class, disp: i32) -> Reg {
    let dst = build::fresh(f, class);
    load(f, Width::W64, dst, at(PLACE, disp));
    dst
}

fn floats(cond: FloatCond, lhs: Reg, rhs: Reg) -> Test {
    let f = Float::F64;
    Test::Float { cond, f, lhs, rhs }
}

/// A block that sets the register and goes on.
fn arm(f: &mut Func, dst: Reg, number: u64, to: Label) -> Label {
    let b = build::label(f);
    build::start(f, b);
    set(f, dst, imm(number));
    jump(f, b, to);
    b
}

/// Asks the three tests in turn, and then whether the answer is less. Where none holds, there is
/// no answer, and its register keeps what it held.
fn is_less(f: &mut Func, s: Summing, tests: [Test; 3]) {
    let (has_answer, answer) = (local(f), local(f));
    let (second, third, answered) = (build::label(f), build::label(f), build::label(f));
    let (merge, some) = (build::label(f), build::label(f));
    let (less, greater) = (build::label(f), build::label(f));
    branch(f, s.body, tests[0], less, second);
    build::start(f, second);
    branch(f, second, tests[1], greater, third);
    let none = arm(f, has_answer, 0, merge);
    build::start(f, third);
    branch(f, third, tests[2], answered, none);
    for (b, number) in [(less, 0), (answered, 1), (greater, 2)] {
        build::start(f, b);
        set(f, has_answer, imm(1));
        set(f, answer, imm(number));
        jump(f, b, merge);
    }
    let (yes, no) = (arm(f, s.picked, 1, s.latch), arm(f, s.picked, 0, s.latch));
    build::start(f, merge);
    branch(f, merge, words(Cond::Eq, has_answer, imm(1)), some, no);
    build::start(f, some);
    branch(f, some, words(Cond::Eq, answer, imm(0)), yes, no);
}

/// Only the loop's own branch is left.
fn answers(r: &mut Run) {
    let s = summing(&mut r.f);
    let (x, y) = (
        loaded(&mut r.f, Class::Float, 8),
        loaded(&mut r.f, Class::Float, 16),
    );
    let tests = [
        floats(FloatCond::Lt, x, y),
        floats(FloatCond::Lt, y, x),
        floats(FloatCond::Eq, x, y),
    ];
    is_less(&mut r.f, s, tests);
    let for_answers = branches(r.simplified(false));
    assert!(for_answers <= 2);
}

/// Neither less nor greater is equal. With `other`, the last test is of another number.
fn equal_words(f: &mut Func, less: Cond, greater: Cond, other: bool) {
    let entry = open(f, 2);
    let (second, third, out) = (build::label(f), build::label(f), build::label(f));
    let (equal, apart) = (build::label(f), build::label(f));
    let bound = 0xFFFF_FFFF_FFFF_FFF0;
    branch(f, entry, words(less, END, imm(bound)), out, second);
    build::start(f, second);
    store(f, Width::W64, at(PLACE, 0), imm(1));
    branch(f, second, words(greater, END, reg(PLACE)), out, third);
    build::start(f, third);
    let fourth = build::label(f);
    branch(f, third, words(less, END, reg(PLACE)), out, fourth);
    build::start(f, fourth);
    let rhs = if other { imm(bound) } else { reg(PLACE) };
    branch(f, fourth, words(Cond::Eq, END, rhs), equal, apart);
    for (b, number) in [(out, 2), (equal, 3), (apart, 4)] {
        build::start(f, b);
        store(f, Width::W64, at(PLACE, 8 * number as i32), imm(number));
        give(f, b, imm(number));
    }
}

fn equalities(r: &mut Run) {
    for (less, greater) in [(Cond::Ult, Cond::Ugt), (Cond::Slt, Cond::Sgt)] {
        equal_words(&mut r.f, less, greater, false);
        let decided = branches(r.simplified(false));
        equal_words(&mut r.f, less, greater, true);
        assert!(decided < branches(r.simplified(false)));
    }
}

/// The lesser of two floats, or the one that is a number. The two tests share an arm.
fn least(r: &mut Run) {
    let f = &mut r.f;
    let s = summing(f);
    let (x, y) = (loaded(f, Class::Float, 8), loaded(f, Class::Float, 16));
    let least = build::fresh(f, Class::Float);
    let (second, other, own, merge) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    branch(f, s.body, floats(FloatCond::Lt, y, x), other, second);
    build::start(f, second);
    branch(f, second, floats(FloatCond::Ne, x, x), other, own);
    for (b, value) in [(other, y), (own, x)] {
        build::start(f, b);
        set(f, least, reg(value));
        jump(f, b, merge);
    }
    build::start(f, merge);
    set(f, s.picked, reg(least));
    jump(f, merge, s.latch);
    let for_least = branches(r.simplified(false));
    assert!(for_least <= 2);
}

/// Two signed bounds of any size, as a flag.
fn between(r: &mut Run) {
    let f = &mut r.f;
    let s = summing(f);
    let x = loaded(f, Class::Int, 8);
    let (second, yes, no) = (build::label(f), build::label(f), build::label(f));
    let low = imm(0xFFFF_FFFF_FFFF_FC00);
    branch(f, s.body, words(Cond::Sge, x, low), second, no);
    build::start(f, second);
    branch(f, second, words(Cond::Sle, x, imm(1000)), yes, no);
    for (b, number) in [(yes, 1), (no, 0)] {
        build::start(f, b);
        set(f, s.picked, imm(number));
        jump(f, b, s.latch);
    }
    let for_span = branches(r.simplified(false));
    assert!(for_span <= 2);
}

/// Each choice stands in an arm of the one before.
fn nested(r: &mut Run) {
    let f = &mut r.f;
    let s = summing(f);
    let (x, y) = (loaded(f, Class::Int, 8), loaded(f, Class::Int, 16));
    let mut from = s.body;
    for level in 0..4 {
        let next = build::label(f);
        let own = build::label(f);
        let rhs = if level % 2 == 0 { reg(y) } else { reg(END) };
        let lhs = if level < 2 { x } else { PLACE };
        branch(f, from, words(Cond::Ult, lhs, rhs), own, next);
        build::start(f, own);
        set(f, s.picked, imm(1000 + level));
        jump(f, own, s.latch);
        build::start(f, next);
        from = next;
    }
    set(f, s.picked, reg(x));
    jump(f, from, s.latch);
    let for_nest = branches(r.simplified(false));
    assert!(for_nest <= 2);
}

pub fn all(r: &mut Run) {
    answers(r);
    equalities(r);
    least(r);
    between(r);
    nested(r);
}
