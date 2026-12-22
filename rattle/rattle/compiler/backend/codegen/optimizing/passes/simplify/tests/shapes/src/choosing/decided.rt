// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What known words and indexes decide, and a step that two loops read.

use crate::lines::{
    at, bin, branch, branches, done, give, jump, load, loads, local, open, set, store, words,
};
use crate::looping::iterators::{STRIDE, steps_after_load};
use crate::{Run, memory};
use ids::{Class, Label};
use machine::Width;
use mid::{BinOp, Cond, FloatCond, Func, Inst, LaneOp, Reg, Test};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};

const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

fn on_lanes(f: &mut Func, op: LaneOp, w: Width, lhs: Reg, rhs: Reg) -> Reg {
    let dst = build::fresh(f, Class::Float);
    let (lhs, rhs) = (reg(lhs), reg(rhs));
    let line = Inst::Lanes {
        op,
        w,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
    dst
}

fn number(f: &mut Func, bits: u64) -> Reg {
    let dst = build::fresh(f, Class::Float);
    set(f, dst, imm(bits));
    dst
}

/// A branch on the sign of `!(bits == 0)`, taken in lanes of the width and moved to a general
/// register.
fn sign_of_test(f: &mut Func, w: Width, bits: u64) {
    let entry = open(f, 1);
    let (known, zero, flip) = (number(f, bits), number(f, 0), number(f, u64::MAX));
    let test = on_lanes(f, LaneOp::Test { cond: Cond::Eq }, w, known, zero);
    let flipped = on_lanes(f, LaneOp::Each { op: BinOp::Xor }, w, test, flip);
    branch_on_sign(f, entry, w, flipped);
}

fn branch_on_sign(f: &mut Func, entry: Label, w: Width, mask: Reg) {
    let word = local(f);
    set(f, word, reg(mask));
    let (held, other) = (build::label(f), build::label(f));
    let (cond, lhs, rhs) = (Cond::Slt, reg(word), imm(0));
    branch(f, entry, Test::Int { cond, w, lhs, rhs }, held, other);
    build::start(f, held);
    store(f, Width::W64, at(PLACE, 8), imm(1));
    done(f, held);
    build::start(f, other);
    done(f, other);
}

/// The opposite of a mask of no lane is known, and that of a mask of some lanes is in the last
/// walk.
fn known_tests(r: &mut Run) {
    for w in [Width::W32, Width::W64] {
        sign_of_test(&mut r.f, w, lanes::units(w));
        assert!(branches(r.simplified(false)) == 0);
    }
    sign_of_test(&mut r.f, Width::W32, 1);
    assert!(branches(r.simplified(false)) == 0);
}

/// How many lines on lanes the blocks hold.
fn lane_lines(f: &Func) -> u32 {
    let mut count = 0;
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        for row in insts.first..insts.first + insts.len {
            if let Inst::Lanes { .. } = f.insts[row as usize] {
                count += 1;
            }
        }
    }
    count
}

/// Stores the `Xor` of two words on lanes.
fn store_xor(f: &mut Func, a: u64, b: u64) {
    let entry = open(f, 1);
    let (lhs, rhs) = (number(f, a), number(f, b));
    let xor = on_lanes(f, LaneOp::Each { op: BinOp::Xor }, Width::W32, lhs, rhs);
    store(f, Width::W64, at(PLACE, 8), reg(xor));
    done(f, entry);
}

/// The last walk folds an `Xor` of two known words, which no earlier rule still looks for.
fn known_xors(r: &mut Run) {
    store_xor(&mut r.f, 0x0123_4567_89AB_CDEF, 0x8000_0000_8000_0000);
    assert!(lane_lines(r.simplified(false)) == 0);
}

/// A branch on the sign of `bits == bits`, taken in lanes of floats.
fn sign_of_self_test(f: &mut Func, w: Width, bits: u64) {
    let entry = open(f, 1);
    let (one, other) = (number(f, bits), number(f, bits));
    let equal = LaneOp::FloatTest {
        cond: FloatCond::Eq,
    };
    let test = on_lanes(f, equal, w, one, other);
    branch_on_sign(f, entry, w, test);
}

/// Finite floats equal themselves, and a word with a NaN stays.
fn known_float_tests(r: &mut Run) {
    for w in [Width::W32, Width::W64] {
        sign_of_self_test(&mut r.f, w, 0x3FF0_0000_3F80_0000);
        assert!(branches(r.simplified(false)) == 0);
    }
    sign_of_self_test(&mut r.f, Width::W32, 0x7FC0_0000_3F80_0000);
    assert!(branches(r.simplified(false)) == 1);
    sign_of_self_test(&mut r.f, Width::W64, 0x7FF8_0000_0000_0000);
    assert!(branches(r.simplified(false)) == 1);
}

/// A field outlasts a store to the array beside it, unless the index may reach the field.
fn fields_beside_items(r: &mut Run) {
    for (last, disp, count) in [(3, 32, 1), (7, 32, 2), (3, 24, 2), (3, -8, 1), (3, -4, 2)] {
        memory::field_past_item(&mut r.f, last, disp);
        assert!(loads(r.simplified(false), Width::W64).0 == count);
    }
}

/// Sums words through a pointer that steps before the load, and goes on to a second loop from the
/// place where the first one ended.
fn stepped_into_next(f: &mut Func) {
    let entry = open(f, 2);
    let (place, next, sum, x) = (local(f), local(f), local(f), local(f));
    let (second, y) = (local(f), local(f));
    let (body, between, again, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, place, reg(PLACE));
    set(f, sum, imm(0));
    jump(f, entry, body);
    build::start(f, body);
    bin(f, BinOp::Add, next, reg(place), imm(STRIDE));
    load(f, Width::W64, x, at(place, 0));
    bin(f, BinOp::Add, sum, reg(sum), reg(x));
    set(f, place, reg(next));
    branch(f, body, words(Cond::Ult, place, reg(END)), body, between);
    build::start(f, between);
    set(f, second, reg(next));
    jump(f, between, again);
    build::start(f, again);
    load(f, Width::W64, y, at(second, 0));
    bin(f, BinOp::Xor, sum, reg(sum), reg(y));
    bin(f, BinOp::Add, second, reg(second), imm(8));
    branch(f, again, words(Cond::Ult, second, reg(END)), again, exit);
    build::start(f, exit);
    give(f, exit, reg(sum));
}

/// The move into the second loop leaves the step free to go below the load of the first.
fn steps_before_loops(r: &mut Run) {
    stepped_into_next(&mut r.f);
    assert!(steps_after_load(r.simplified(false)));
}

pub fn cases(r: &mut Run) {
    known_tests(r);
    known_xors(r);
    known_float_tests(r);
    fields_beside_items(r);
    steps_before_loops(r);
}
