// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests that follow from the gap between two words.

use crate::{report, simplified};
use ids::{Class, Label};
use machine::{Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

const A: Reg = Reg { id: 0 };

const B: Reg = Reg { id: 1 };

/// The difference of the two.
const REST: Reg = Reg { id: 2 };

/// One of the two and a number.
const SUM: Reg = Reg { id: 3 };

/// The difference less 8.
const LESS: Reg = Reg { id: 4 };

/// In `moves`: the loaded word, its sum with `A`, and that with the number.
const STEP: Reg = Reg { id: 3 };

const REACHED: Reg = Reg { id: 4 };

const MOVED: Reg = Reg { id: 5 };

fn int(cond: Cond, lhs: Reg, rhs: Operand) -> Test {
    let (w, lhs) = (Width::W64, reg(lhs));
    Test::Int { cond, w, lhs, rhs }
}

fn line(f: &mut Func, op: BinOp, lhs: Reg, rhs: Operand) {
    let dst = build::fresh(f, Class::Int);
    let (s, lhs) = (Size::S64, reg(lhs));
    let line = Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
}

fn open(f: &mut Func) -> Label {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    let entry = build::label(f);
    build::start(f, entry);
    entry
}

fn traps(f: &mut Func, from: Reg, taken: Reg, by: u64, tests: &[Test]) {
    let entry = open(f);
    line(f, BinOp::Sub, from, reg(taken));
    line(f, BinOp::Add, taken, imm(by));
    line(f, BinOp::Add, REST, imm(8u64.wrapping_neg()));
    trap_at(f, entry, tests);
}

/// Adds a loaded word and then a number to `A`.
fn moves(f: &mut Func, by: u64, tests: &[Test]) {
    let entry = open(f);
    line(f, BinOp::Sub, B, reg(A));
    let (base, index) = (Base::Reg { reg: B }, Index::None);
    let (w, dst) = (Width::W64, build::fresh(f, Class::Int));
    let addr = Addr {
        base,
        index,
        disp: 0,
    };
    build::push(f, Inst::Load { w, dst, addr });
    line(f, BinOp::Add, A, reg(STEP));
    line(f, BinOp::Add, REACHED, imm(by));
    trap_at(f, entry, tests);
}

/// Traps at the first test that holds, each in a way of its own.
fn trap_at(f: &mut Func, mut at: Label, tests: &[Test]) {
    for (place, &test) in tests.iter().enumerate() {
        let (yes, no) = (build::label(f), build::label(f));
        build::end(f, at, Term::Branch { test, yes, no });
        build::start(f, yes);
        let addr = Addr {
            base: Base::Reg { reg: A },
            index: Index::None,
            disp: 8 * place as i32,
        };
        let (w, src) = (Width::W64, reg(B));
        build::push(f, Inst::Store { w, addr, src });
        build::end(f, yes, Term::Stuck);
        build::start(f, no);
        at = no;
    }
    let first = f.noperands;
    build::push_operand(f, reg(SUM));
    let values = support::run::from(first, first + 1);
    build::end(f, at, Term::Return { values });
}

fn store(f: &mut Func, disp: i32) {
    let (base, index) = (Base::Reg { reg: A }, Index::None);
    let (w, addr, src) = (Width::W64, Addr { base, index, disp }, reg(B));
    build::push(f, Inst::Store { w, addr, src });
}

/// Two ways, on which `first` and then `second` hold of the words, meet to ask for their difference.
fn meets(f: &mut Func, first: Cond, second: Cond) {
    build::clear(f);
    for _ in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 2);
    let [entry, one, other, join, none, some, end] = [0; 7].map(|_| build::label(f));
    for (at, cond, yes, no) in [(entry, first, one, other), (other, second, join, end)] {
        build::start(f, at);
        let test = int(cond, A, reg(B));
        build::end(f, at, Term::Branch { test, yes, no });
    }
    for (at, to, disp) in [(one, join, 0), (none, end, 8), (some, end, 16)] {
        build::start(f, at);
        store(f, disp);
        build::end(f, at, Term::Jump { to });
    }
    build::start(f, join);
    line(f, BinOp::Sub, B, reg(A));
    let (test, yes, no) = (int(Cond::Eq, REST, imm(0)), none, some);
    build::end(f, join, Term::Branch { test, yes, no });
    build::start(f, end);
    let values = support::run::from(f.noperands, f.noperands);
    build::end(f, end, Term::Return { values });
}

fn count_tests(f: &Func) -> usize {
    let blocks = f.blocks[..f.nblocks].iter();
    blocks
        .filter(|block| matches!(block.term, Term::Branch { .. }))
        .count()
}

fn check(t: &mut Tables, name: &str, left: usize) {
    let is_done = simplified(t, false);
    report(name, is_done && count_tests(t.function) == left);
}

pub fn run(t: &mut Tables) {
    let reaches = int(Cond::Uge, A, reg(B));
    for (name, room, left) in [
        ("a word below another has room for one more", 1, 1),
        ("it may have no room for two", 2, 2),
    ] {
        let wraps = int(Cond::Ugt, A, imm(u64::MAX - room));
        traps(t.function, B, A, 1, &[reaches, wraps]);
        check(t, name, left);
    }

    let (large, far) = (int(Cond::Ugt, B, imm(1000)), int(Cond::Ugt, REST, imm(4)));
    for (name, by, left) in [
        ("a small difference bounds its first word", 4, 2),
        ("a lower bound does not follow", 3, 3),
    ] {
        let passes = int(Cond::Ugt, A, reg(SUM));
        traps(t.function, A, B, by, &[large, far, passes]);
        check(t, name, left);
    }

    let (under, near) = (int(Cond::Ult, B, reg(A)), int(Cond::Ult, REST, imm(8)));
    for (name, by, left) in [
        ("a large difference leaves room between the two", 7, 2),
        ("the room ends at the difference", 8, 3),
    ] {
        let passes = int(Cond::Uge, SUM, reg(B));
        traps(t.function, B, A, by, &[under, near, passes]);
        check(t, name, left);
    }

    for (name, cond, left) in [
        ("the difference of equal words is 0", Cond::Ne, 1),
        ("that of words in order may be more", Cond::Ugt, 2),
    ] {
        let tests = [int(cond, A, reg(B)), int(Cond::Ne, REST, imm(0))];
        traps(t.function, B, A, 1, &tests);
        check(t, name, left);
    }

    let (large, past) = (int(Cond::Ugt, A, imm(1000)), int(Cond::Ugt, SUM, reg(B)));
    for (name, least, left) in [
        ("a difference less 8 keeps what the gap leaves", 12, 2),
        ("and no more", 13, 3),
    ] {
        let short = int(Cond::Ult, LESS, imm(least));
        traps(t.function, B, A, 20, &[large, past, short]);
        check(t, name, left);
    }

    let (over, long) = (int(Cond::Ugt, A, reg(B)), int(Cond::Ugt, STEP, imm(100)));
    let (back, passes) = (1u64.wrapping_neg(), int(Cond::Uge, MOVED, reg(B)));
    for (name, by, least, room, left) in [
        ("a sum and 1 more lie below the end", 1, 1, 102, 4),
        ("with 2 more they may reach it", 2, 1, 102, 5),
        ("a sum less 1 lies below the end", back, 1, 100, 4),
        ("less 2 it may wrap", back - 1, 1, 100, 5),
    ] {
        let (none, short) = (
            int(Cond::Ult, STEP, imm(least)),
            int(Cond::Ult, REST, imm(room)),
        );
        moves(t.function, by, &[over, long, none, short, passes]);
        check(t, name, left);
    }

    meets(t.function, Cond::Ult, Cond::Eq);
    check(t, "each way knows whether the difference is 0", 2);
}
