// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests for overflow of signed words: gone where the reach of the terms rules it out, and else in
//! the form that selection reads from flags.

use crate::Run;
use crate::lines::{at, bin, branch, branches, done, load, local, open, store, words};
use ids::Label;
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

fn extended(f: &mut Func, from: Width, src: Reg) -> Reg {
    let (dst, to) = (local(f), Size::S64);
    build::push(f, Inst::Sext { from, to, dst, src });
    dst
}

/// Goes on where the low half of `whole`, with its sign extended, is `whole`.
fn fits(f: &mut Func, from: Label, whole: Reg) {
    let kept = extended(f, Width::W32, whole);
    let (fails, rest) = (build::label(f), build::label(f));
    branch(f, from, words(Cond::Ne, kept, reg(whole)), fails, rest);
    build::start(f, fails);
    done(f, fails);
    build::start(f, rest);
    store(f, Width::W32, at(PLACE, 16), reg(whole));
    done(f, rest);
}

/// The operation on two signed numbers of the width, taken on whole words.
fn exact(f: &mut Func, op: BinOp, w: Width) {
    let entry = open(f, 1);
    let (a, b, whole) = (local(f), local(f), local(f));
    load(f, w, a, at(PLACE, 0));
    load(f, w, b, at(PLACE, 8));
    let (x, y) = (extended(f, w, a), extended(f, w, b));
    bin(f, op, whole, reg(x), reg(y));
    fits(f, entry, whole);
}

/// Goes on where the product of a whole word, or of a half with its sign extended, and such a half
/// fits one word.
fn multiplied(f: &mut Func, w: Width) {
    let entry = open(f, 1);
    let (a, b, low, high, sign) = (local(f), local(f), local(f), local(f), local(f));
    load(f, w, a, at(PLACE, 0));
    load(f, Width::W32, b, at(PLACE, 8));
    let (x, y) = (extended(f, w, a), extended(f, Width::W32, b));
    bin(f, BinOp::Mul, low, reg(x), reg(y));
    bin(f, BinOp::MulHighSigned, high, reg(x), reg(y));
    bin(f, BinOp::Sar, sign, reg(low), imm(63));
    let (fails, rest) = (build::label(f), build::label(f));
    branch(f, entry, words(Cond::Ne, high, reg(sign)), fails, rest);
    build::start(f, fails);
    done(f, fails);
    build::start(f, rest);
    store(f, Width::W64, at(PLACE, 16), reg(low));
    done(f, rest);
}

/// Adds `step` to a signed number that is below another.
fn counted(f: &mut Func, step: u64) {
    let entry = open(f, 1);
    let (a, b, whole) = (local(f), local(f), local(f));
    load(f, Width::W32, a, at(PLACE, 0));
    load(f, Width::W32, b, at(PLACE, 8));
    let (inside, outside) = (build::label(f), build::label(f));
    let (cond, w, lhs, rhs) = (Cond::Slt, Width::W32, reg(a), reg(b));
    branch(f, entry, Test::Int { cond, w, lhs, rhs }, inside, outside);
    build::start(f, outside);
    done(f, outside);
    build::start(f, inside);
    let x = extended(f, Width::W32, a);
    bin(f, BinOp::Add, whole, reg(x), imm(step));
    fits(f, inside, whole);
}

fn tests_words(f: &Func) -> bool {
    for b in 0..f.nblocks {
        if let Term::Branch {
            test: Test::Int { w: Width::W64, .. },
            ..
        } = f.blocks[b].term
        {
            return true;
        }
    }
    false
}

pub fn cases(r: &mut Run) {
    for op in [BinOp::Add, BinOp::Sub, BinOp::Mul] {
        exact(&mut r.f, op, Width::W16);
        assert!(branches(r.simplified(false)) == 0);
        exact(&mut r.f, op, Width::W32);
        let f = r.simplified(false);
        assert!(branches(f) == 1 && !tests_words(f));
    }
    multiplied(&mut r.f, Width::W32);
    assert!(branches(r.simplified(false)) == 0);
    multiplied(&mut r.f, Width::W64);
    assert!(branches(r.simplified(false)) == 1);
    counted(&mut r.f, 1);
    assert!(branches(r.simplified(false)) == 1);
    counted(&mut r.f, 2);
    assert!(branches(r.simplified(false)) == 2);
}
