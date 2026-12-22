// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests for overflow of a sum of 128 bits: gone where the terms are too small to overflow.

use crate::Run;
use crate::lines::{at, bin, branch, branches, done, load, local, open, store, words};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Reg, UnOp};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

fn loaded(f: &mut Func, disp: i32) -> Reg {
    let dst = local(f);
    load(f, Width::W64, dst, at(PLACE, disp));
    dst
}

fn made(f: &mut Func, op: BinOp, a: Reg, b: Reg) -> Reg {
    let dst = local(f);
    bin(f, op, dst, reg(a), reg(b));
    dst
}

fn flag(f: &mut Func, cond: Cond, a: Reg, b: Reg) -> Reg {
    let (dst, test) = (local(f), words(cond, a, reg(b)));
    build::push(f, Inst::Set { test, dst });
    dst
}

fn complement(f: &mut Func, src: Reg) -> Reg {
    let (dst, op, s) = (local(f), UnOp::Not, Size::S64);
    build::push(f, Inst::Un { op, s, dst, src });
    dst
}

/// Asks whether a product is above the complement of a sum of two words, or with `more` of three.
fn product_and_sum(f: &mut Func, more: bool) {
    let entry = open(f, 1);
    let (a, b, x, y) = (loaded(f, 0), loaded(f, 8), loaded(f, 16), loaded(f, 24));
    let mut low = made(f, BinOp::Add, a, b);
    let mut high = flag(f, Cond::Ult, low, a);
    if more {
        let (first, third) = (low, loaded(f, 32));
        low = made(f, BinOp::Add, first, third);
        let carry = flag(f, Cond::Ult, low, first);
        high = made(f, BinOp::Add, high, carry);
    }
    let (lower, upper) = (made(f, BinOp::Mul, x, y), made(f, BinOp::MulHigh, x, y));
    let (room_low, room_high) = (complement(f, low), complement(f, high));
    let tied = flag(f, Cond::Ugt, lower, room_low);
    let apart = flag(f, Cond::Ugt, upper, room_high);
    let (dst, test) = (local(f), words(Cond::Eq, upper, reg(room_high)));
    let (yes, no) = (reg(tied), reg(apart));
    build::push(f, Inst::Select { test, dst, yes, no });
    let (fails, rest) = (build::label(f), build::label(f));
    branch(f, entry, words(Cond::Ne, dst, imm(0)), fails, rest);
    build::start(f, fails);
    done(f, fails);
    build::start(f, rest);
    store(f, Width::W64, at(PLACE, 40), reg(upper));
    done(f, rest);
}

pub fn cases(r: &mut Run) {
    product_and_sum(&mut r.f, false);
    assert!(branches(r.simplified(false)) == 0);
    product_and_sum(&mut r.f, true);
    assert!(branches(r.simplified(false)) == 1);
}
