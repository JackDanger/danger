// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Folds by `max` over a few floats, tests for a NaN, loops over digits, short searches and
//! lines of arms that cost nothing.

use crate::lines::{
    at, bin, branch, done, jump, load, local, loops, open, selects, set, store, words,
};
use crate::{Run, floats};
use ids::{Class, FnId, Label};
use machine::{Float, Scale, Size, Width};
use mid::{
    Addr, Base, BinOp, Cond, DivOp, FloatCond, FloatOp, Func, Index, Inst, Operand, Reg, Test,
};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};

const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

const UNKNOWN: Reg = Reg { id: 2 };

fn flag(f: &mut Func, cond: FloatCond, lhs: Reg, rhs: Reg) -> Reg {
    let dst = local(f);
    let test = Test::Float {
        cond,
        f: Float::F64,
        lhs,
        rhs,
    };
    build::push(f, Inst::Set { test, dst });
    dst
}

/// Ends `from` with `kept = x` unless `low <= high` or `x` is a NaN. Returns the open block after.
fn keep(f: &mut Func, from: Label, kept: Reg, x: Reg, low: Reg, high: Reg) -> Label {
    let (takes, next) = (build::label(f), build::label(f));
    let (order, nan) = (
        flag(f, FloatCond::Le, low, high),
        flag(f, FloatCond::Ne, x, x),
    );
    let joined = local(f);
    bin(f, BinOp::Or, joined, reg(order), reg(nan));
    branch(f, from, words(Cond::Ne, joined, imm(0)), next, takes);
    build::start(f, takes);
    set(f, kept, reg(x));
    jump(f, takes, next);
    build::start(f, next);
    next
}

/// For each row of a list, the greatest of 0 and three floats. With `ends`, a row may be shorter.
fn greatest_of_rows(f: &mut Func, ends: bool) {
    let entry = open(f, 3);
    let (most, x) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    let (count, place) = (local(f), local(f));
    let (row, body, step) = (build::label(f), build::label(f), build::label(f));
    let (next, exit) = (build::label(f), build::label(f));
    jump(f, entry, row);
    build::start(f, row);
    set(f, most, imm(0));
    set(f, count, imm(0));
    set(f, place, reg(PLACE));
    jump(f, row, body);
    build::start(f, body);
    load(f, Width::W64, x, at(place, 8));
    let kept = keep(f, body, most, x, x, most);
    if ends {
        branch(f, kept, words(Cond::Eq, count, reg(UNKNOWN)), next, step);
    } else {
        jump(f, kept, step);
    }
    build::start(f, step);
    bin(f, BinOp::Add, place, reg(place), imm(8));
    bin(f, BinOp::Add, count, reg(count), imm(1));
    branch(f, step, words(Cond::Ult, count, imm(3)), body, next);
    build::start(f, next);
    store(f, Width::W64, at(PLACE, 0), reg(most));
    bin(f, BinOp::Add, PLACE, reg(PLACE), imm(64));
    branch(f, next, words(Cond::Ult, PLACE, reg(END)), row, exit);
    build::start(f, exit);
    done(f, exit);
}

fn nan_tests(f: &Func) -> u32 {
    let mut count = 0;
    for k in 0..f.ninsts {
        if let Inst::Select {
            test: Test::Float { lhs, rhs, .. },
            ..
        } = f.insts[k]
        {
            count += (lhs.id == rhs.id) as u32;
        }
    }
    count
}

/// What `max` or `min` writes for 0 and a float, with 0 as the side that is kept or the other.
fn beside_zero(f: &mut Func, greater: bool, keeps_zero: bool) {
    let entry = open(f, 1);
    let (zero, x) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    set(f, zero, imm(0));
    load(f, Width::W64, x, at(PLACE, 0));
    let (kept, other) = if keeps_zero { (zero, x) } else { (x, zero) };
    let (low, high) = if greater {
        (other, kept)
    } else {
        (kept, other)
    };
    let order = flag(f, FloatCond::Le, low, high);
    let nan = flag(f, FloatCond::Ne, other, other);
    let (joined, dst) = (local(f), build::fresh(f, Class::Float));
    bin(f, BinOp::Or, joined, reg(order), reg(nan));
    let (test, yes, no) = (words(Cond::Ne, joined, imm(0)), reg(kept), reg(other));
    build::push(f, Inst::Select { test, dst, yes, no });
    store(f, Width::W64, at(PLACE, 8), reg(dst));
    done(f, entry);
}

fn unrolled_folds(r: &mut Run) {
    greatest_of_rows(&mut r.f, false);
    assert!(floats::branches(r.simplified(true)).0 == 0);
    assert!(nan_tests(&r.f) == 0);
    greatest_of_rows(&mut r.f, true);
    assert!(floats::branches(r.simplified(true)).0 > 0);
    for (greater, keeps_zero) in [(true, true), (false, true), (true, false)] {
        beside_zero(&mut r.f, greater, keeps_zero);
        assert!(selects(r.simplified(false)) == 1);
    }
}

fn item(nth: Reg) -> Addr {
    Addr {
        base: Base::Reg { reg: PLACE },
        index: Index::Scaled {
            reg: nth,
            scale: Scale::X8,
        },
        disp: 0,
    }
}

/// For each row of a list, the place of the least of floats 0, 2, 3 and 4, as one number or as two.
fn places_of_rows(f: &mut Func, two: bool) {
    let entry = open(f, 2);
    let (least, x) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    let (count, first, second) = (local(f), local(f), local(f));
    let (row, body, takes) = (build::label(f), build::label(f), build::label(f));
    let (step, next, exit) = (build::label(f), build::label(f), build::label(f));
    jump(f, entry, row);
    build::start(f, row);
    set(f, count, imm(2));
    set(f, first, imm(0));
    set(f, second, imm(0));
    jump(f, row, body);
    build::start(f, body);
    load(f, Width::W64, x, item(count));
    load(f, Width::W64, least, item(first));
    let test = Test::Float {
        cond: FloatCond::Lt,
        f: Float::F64,
        lhs: x,
        rhs: least,
    };
    branch(f, body, test, takes, step);
    build::start(f, takes);
    set(f, first, reg(count));
    if two {
        bin(f, BinOp::Mul, second, reg(count), imm(7));
    }
    jump(f, takes, step);
    build::start(f, step);
    bin(f, BinOp::Add, count, reg(count), imm(1));
    branch(f, step, words(Cond::Ult, count, imm(5)), body, next);
    build::start(f, next);
    store(f, Width::W64, item(first), reg(second));
    bin(f, BinOp::Add, PLACE, reg(PLACE), imm(64));
    branch(f, next, words(Cond::Ult, PLACE, reg(END)), row, exit);
    build::start(f, exit);
    done(f, exit);
}

fn loads_by_index(f: &Func) -> bool {
    for k in 0..f.ninsts {
        if let Inst::Load {
            addr:
                Addr {
                    index: Index::Scaled { .. },
                    ..
                },
            ..
        } = f.insts[k]
        {
            return true;
        }
    }
    false
}

fn unrolled_places(r: &mut Run) {
    places_of_rows(&mut r.f, false);
    assert!(floats::branches(r.simplified(true)).0 == 0);
    assert!(!loads_by_index(&r.f));
    places_of_rows(&mut r.f, true);
    assert!(floats::branches(r.simplified(true)).0 > 0);
}

/// The least and the greatest float of a list.
fn bounds(f: &mut Func) {
    let entry = open(f, 2);
    let (least, most) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    let x = build::fresh(f, Class::Float);
    let (body, exit) = (build::label(f), build::label(f));
    load(f, Width::W64, least, at(PLACE, 0));
    load(f, Width::W64, most, at(PLACE, 8));
    jump(f, entry, body);
    build::start(f, body);
    load(f, Width::W64, x, at(PLACE, 16));
    let lowered = keep(f, body, least, x, least, x);
    let raised = keep(f, lowered, most, x, x, most);
    bin(f, BinOp::Add, PLACE, reg(PLACE), imm(8));
    branch(f, raised, words(Cond::Ult, PLACE, reg(END)), body, exit);
    build::start(f, exit);
    store(f, Width::W64, at(PLACE, 0), reg(least));
    store(f, Width::W64, at(PLACE, 8), reg(most));
    done(f, exit);
}

fn own_nan_tests(r: &mut Run) {
    bounds(&mut r.f);
    assert!(floats::branches(r.simplified(false)).0 == 4);
}

fn divide(f: &mut Func, dst: Reg, lhs: Operand, rhs: Operand) {
    let (op, s) = (DivOp::Div, Size::S64);
    build::push(
        f,
        Inst::Div {
            op,
            s,
            dst,
            lhs,
            rhs,
        },
    );
}

/// Ten turns that call, each with a tenth of the last turn's number, which `divides` a word or not.
fn digits(f: &mut Func, divides: bool) {
    let entry = open(f, 2);
    let (by, part) = (local(f), local(f));
    let (body, exit) = (build::label(f), build::label(f));
    set(f, by, imm(1_000_000_000));
    jump(f, entry, body);
    build::start(f, body);
    if divides {
        divide(f, part, reg(END), reg(by));
    } else {
        bin(f, BinOp::Add, part, reg(END), reg(by));
    }
    store(f, Width::W64, at(PLACE, 0), reg(part));
    let call = Inst::Call {
        callee: FnId { id: 1 },
        args: support::run::EMPTY,
        results: support::run::EMPTY,
    };
    build::push(f, call);
    divide(f, by, reg(by), imm(10));
    branch(f, body, words(Cond::Ne, by, imm(0)), body, exit);
    build::start(f, exit);
    done(f, exit);
}

/// Six turns that each hold a loop, whose length a quotient by the turn's number gives.
fn bars(f: &mut Func) {
    let entry = open(f, 2);
    let (by, left) = (local(f), local(f));
    let (body, inner) = (build::label(f), build::label(f));
    let (step, exit) = (build::label(f), build::label(f));
    set(f, by, imm(100_000));
    jump(f, entry, body);
    build::start(f, body);
    divide(f, left, reg(END), reg(by));
    jump(f, body, inner);
    build::start(f, inner);
    store(f, Width::W64, at(left, 0), reg(PLACE));
    bin(f, BinOp::Shr, left, reg(left), imm(1));
    branch(f, inner, words(Cond::Ne, left, imm(0)), inner, step);
    build::start(f, step);
    divide(f, by, reg(by), imm(10));
    branch(f, step, words(Cond::Ne, by, imm(0)), body, exit);
    build::start(f, exit);
    done(f, exit);
}

/// A loop that only calls.
fn calls(f: &mut Func, turns: u64) {
    let entry = open(f, 1);
    let count = local(f);
    let (body, exit) = (build::label(f), build::label(f));
    set(f, count, imm(0));
    jump(f, entry, body);
    build::start(f, body);
    let call = Inst::Call {
        callee: FnId { id: 1 },
        args: support::run::EMPTY,
        results: support::run::EMPTY,
    };
    build::push(f, call);
    bin(f, BinOp::Add, count, reg(count), imm(1));
    branch(f, body, words(Cond::Ult, count, imm(turns)), body, exit);
    build::start(f, exit);
    done(f, exit);
}

fn unrolled_digits(r: &mut Run) {
    for (turns, left) in [(8, 0), (9, 1)] {
        calls(&mut r.f, turns);
        assert!(loops(r.simplified(true)) == left);
    }
    bars(&mut r.f);
    assert!(loops(r.simplified(true)) == 6);
    digits(&mut r.f, true);
    assert!(loops(r.simplified(true)) == 0);
    digits(&mut r.f, false);
    assert!(loops(r.simplified(true)) == 1);
}

/// For each row of a list, the address of the least of its first word and `turns` words elsewhere.
fn least_by_address(f: &mut Func, turns: Operand) {
    let entry = open(f, 3);
    let (least, x, best, place, count) = (local(f), local(f), local(f), local(f), local(f));
    let (row, body, takes) = (build::label(f), build::label(f), build::label(f));
    let (step, next, exit) = (build::label(f), build::label(f), build::label(f));
    jump(f, entry, row);
    build::start(f, row);
    set(f, best, reg(PLACE));
    set(f, count, imm(0));
    bin(f, BinOp::Xor, place, reg(PLACE), reg(END));
    jump(f, row, body);
    build::start(f, body);
    load(f, Width::W64, x, at(place, 0));
    load(f, Width::W64, least, at(best, 0));
    branch(f, body, words(Cond::Ult, x, reg(least)), takes, step);
    build::start(f, takes);
    set(f, best, reg(place));
    jump(f, takes, step);
    build::start(f, step);
    bin(f, BinOp::Add, place, reg(place), imm(8));
    bin(f, BinOp::Add, count, reg(count), imm(1));
    branch(f, step, words(Cond::Ult, count, turns), body, next);
    build::start(f, next);
    store(f, Width::W64, at(PLACE, 0), reg(best));
    bin(f, BinOp::Add, PLACE, reg(PLACE), imm(128));
    branch(f, next, words(Cond::Ult, PLACE, reg(END)), row, exit);
    build::start(f, exit);
    done(f, exit);
}

fn is_chosen(f: &Func, place: Reg) -> bool {
    for k in 0..f.ninsts {
        if let Inst::Select { dst, .. } = f.insts[k] {
            if dst.id == place.id {
                return true;
            }
        }
    }
    false
}

fn loads_by_choice(f: &Func) -> bool {
    for k in 0..f.ninsts {
        if let Inst::Load {
            addr:
                Addr {
                    base: Base::Reg { reg: place },
                    ..
                },
            ..
        } = f.insts[k]
        {
            if is_chosen(f, place) {
                return true;
            }
        }
    }
    false
}

/// No load waits for a select, and a long search keeps its branch.
fn unrolled_searches(r: &mut Run) {
    least_by_address(&mut r.f, imm(3));
    assert!(selects(r.simplified(true)) > 0);
    assert!(!loads_by_choice(&r.f));
    least_by_address(&mut r.f, reg(UNKNOWN));
    assert!(selects(r.simplified(true)) == 0);
}

/// A choice by a bit between arms of three lines and two, which start with the same two or not.
fn stepped(f: &mut Func, shares: bool) {
    let entry = open(f, 2);
    let (bit, next) = (local(f), local(f));
    let (set_arm, clear_arm, merge) = (build::label(f), build::label(f), build::label(f));
    bin(f, BinOp::And, bit, reg(END), imm(0x8000));
    branch(f, entry, words(Cond::Ne, bit, imm(0)), set_arm, clear_arm);
    build::start(f, set_arm);
    bin(f, BinOp::Mul, next, reg(END), imm(11));
    bin(f, BinOp::Rol, next, reg(next), imm(5));
    bin(f, BinOp::Xor, next, reg(next), imm(0x1021));
    jump(f, set_arm, merge);
    build::start(f, clear_arm);
    bin(
        f,
        BinOp::Mul,
        next,
        reg(END),
        imm(if shares { 11 } else { 13 }),
    );
    bin(f, BinOp::Rol, next, reg(next), imm(5));
    jump(f, clear_arm, merge);
    build::start(f, merge);
    store(f, Width::W64, at(PLACE, 0), reg(next));
    done(f, merge);
}

/// A loop that stores `op` of the magnitude of a float and itself where it is below another, or
/// with `numbers` where it is no NaN.
fn magnitudes(f: &mut Func, op: FloatOp, numbers: bool) {
    let entry = open(f, 2);
    let (x, y) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    let (size, bits) = (build::fresh(f, Class::Float), local(f));
    let (head, below, merge) = (build::label(f), build::label(f), build::label(f));
    let exit = build::label(f);
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W64, x, at(PLACE, 0));
    load(f, Width::W64, y, at(PLACE, 8));
    let test = Test::Float {
        cond: if numbers {
            FloatCond::Eq
        } else {
            FloatCond::Lt
        },
        f: Float::F64,
        lhs: x,
        rhs: if numbers { x } else { y },
    };
    branch(f, head, test, below, merge);
    build::start(f, below);
    set(f, bits, reg(x));
    bin(f, BinOp::And, bits, reg(bits), imm(u64::MAX >> 1));
    set(f, size, reg(bits));
    let line = Inst::FloatBin {
        op,
        f: Float::F64,
        dst: y,
        lhs: size,
        rhs: x,
    };
    build::push(f, line);
    jump(f, below, merge);
    build::start(f, merge);
    store(f, Width::W64, at(PLACE, 8), reg(y));
    bin(f, BinOp::Add, PLACE, reg(PLACE), imm(16));
    branch(f, merge, words(Cond::Ult, PLACE, reg(END)), head, exit);
    build::start(f, exit);
    done(f, exit);
}

fn free_lines(r: &mut Run) {
    for shares in [true, false] {
        stepped(&mut r.f, shares);
        assert!((selects(r.simplified(false)) == 1) == shares);
    }
    for (op, numbers, picks) in [
        (FloatOp::Mul, false, 1),
        (FloatOp::Div, false, 0),
        (FloatOp::Mul, true, 0),
    ] {
        magnitudes(&mut r.f, op, numbers);
        assert!(selects(r.simplified(false)) == picks);
    }
}

pub fn all(r: &mut Run) {
    let before = r.lanes;
    r.lanes = lanes::NONE;
    unrolled_folds(r);
    unrolled_places(r);
    own_nan_tests(r);
    unrolled_digits(r);
    unrolled_searches(r);
    free_lines(r);
    r.lanes = before;
}
