// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// What a test of a byte's low bits teaches, and questions to an order of two keys.
use crate::Run;
use crate::lines::{
    at, branch, give, jump, load, local, open, selects, set, store, tests_of, words,
};
use expand::picks::table_join;
use ids::Case;
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Otherwise, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

/// Stores what lies at `PLACE`, loaded at `w`, if its low byte is a letter and it is not above 242.
fn letter(f: &mut Func, w: Width) {
    let entry = open(f, 1);
    let (x, past) = (local(f), local(f));
    let (inside, kept, out) = (build::label(f), build::label(f), build::label(f));
    load(f, w, x, at(PLACE, 0));
    let line = Inst::Bin {
        op: BinOp::Add,
        s: Size::S32,
        dst: past,
        lhs: reg(x),
        rhs: imm(0xffff_ff9f),
    };
    build::push(f, line);
    let test = Test::Int {
        cond: Cond::Ule,
        w: Width::W8,
        lhs: reg(past),
        rhs: imm(12),
    };
    branch(f, entry, test, inside, out);
    build::start(f, inside);
    store(f, Width::W64, at(PLACE, 8), imm(1));
    branch(f, inside, words(Cond::Uge, x, imm(243)), out, kept);
    build::start(f, kept);
    store(f, Width::W64, at(PLACE, 16), reg(x));
    jump(f, kept, out);
    build::start(f, out);
    give(f, out, imm(0));
}

fn pick(f: &mut Func, test: Test, yes: Operand, no: Operand) -> Reg {
    let dst = local(f);
    build::push(f, Inst::Select { test, dst, yes, no });
    dst
}

/// Stores a word if an order of two keys, whose last number is `greater`, is below 2.
fn then(f: &mut Func, greater: u64) {
    let entry = open(f, 5);
    let (a, b, c, d) = (Reg { id: 1 }, Reg { id: 2 }, Reg { id: 3 }, Reg { id: 4 });
    let first = pick(f, words(Cond::Slt, a, reg(b)), imm(0), imm(greater));
    let apart = pick(f, words(Cond::Slt, c, reg(d)), imm(0), imm(2));
    let second = pick(f, words(Cond::Eq, c, reg(d)), imm(1), reg(apart));
    let order = pick(f, words(Cond::Eq, a, reg(b)), reg(second), reg(first));
    let (kept, out) = (build::label(f), build::label(f));
    branch(f, entry, words(Cond::Ult, order, imm(2)), kept, out);
    build::start(f, kept);
    store(f, Width::W64, at(PLACE, 0), imm(1));
    jump(f, kept, out);
    build::start(f, out);
    give(f, out, imm(0));
}

/// Gives a word where it isn't 0, and else `other`.
fn unless_zero(f: &mut Func, other: u64) {
    let entry = open(f, 1);
    let picked = pick(f, words(Cond::Ne, PLACE, imm(0)), reg(PLACE), imm(other));
    give(f, entry, reg(picked));
}

/// A switch whose three arms pick 1, `middle` and 0.
fn three(f: &mut Func, middle: u64) -> Term {
    let entry = open(f, 1);
    let (picked, join) = (local(f), build::label(f));
    let arms = [build::label(f), build::label(f), build::label(f)];
    let first = f.ncases;
    for k in 0..3 {
        let (key, to) = (k as u64, arms[k]);
        build::push_case(f, Case { key, to });
    }
    let end = Term::Switch {
        on: PLACE,
        cases: support::run::from(first, first + 3),
        otherwise: Otherwise::Stuck,
    };
    build::end(f, entry, end);
    for (arm, number) in [(arms[0], 1), (arms[1], middle), (arms[2], 0)] {
        build::start(f, arm);
        set(f, picked, imm(number));
        jump(f, arm, join);
    }
    build::start(f, join);
    give(f, join, reg(picked));
    end
}

pub fn cases(r: &mut Run) {
    for (w, left) in [(Width::W8, 0), (Width::W16, 1)] {
        letter(&mut r.f, w);
        assert!(tests_of(r.simplified(false), 243).0 == left);
    }
    for (greater, left) in [(2, 0), (3, 1)] {
        then(&mut r.f, greater);
        assert!(tests_of(r.simplified(false), 2).0 == left);
    }
    for (other, left) in [(0, 0), (5, 1)] {
        unless_zero(&mut r.f, other);
        assert!(selects(r.simplified(false)) == left);
    }
    for (middle, is_table) in [(0, false), (7, true)] {
        let end = three(&mut r.f, middle);
        assert!(table_join(&r.f, end).is_some() == is_table);
    }
}
