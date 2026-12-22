// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lines on floats that are folded, numbered, or freed to leave a loop.

use crate::Run;
use crate::floats::{PLACE, divides};
use crate::lines::{
    at, bin, branch, done, jump, load, local, open, set, store, stores_number, words,
};
use ids::Class;
use machine::{Float, Size, Width};
use mid::{BinOp, Cond, FloatOp, Func, Inst, LaneOp, Reg, Term};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};

const END: Reg = Reg { id: 1 };

fn quotient(f: &mut Func, format: Float, lhs: Reg, rhs: Reg) -> Reg {
    let dst = build::fresh(f, Class::Float);
    let line = Inst::FloatBin {
        op: FloatOp::Div,
        f: format,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
    dst
}

/// Stores the bits of the quotient of two known doubles.
fn known_quotient(f: &mut Func, a: u64, b: u64) {
    let entry = open(f, 1);
    let (lhs, rhs) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    set(f, lhs, imm(a));
    set(f, rhs, imm(b));
    let (result, word) = (quotient(f, Float::F64, lhs, rhs), local(f));
    set(f, word, reg(result));
    store(f, Width::W64, at(PLACE, 0), reg(word));
    done(f, entry);
}

const ONE: u64 = 0x3ff0_0000_0000_0000;

/// A quotient by 0, one of an infinity, and one with a subnormal side or result stay.
fn folded(r: &mut Run) {
    known_quotient(&mut r.f, ONE, 0x4018_0000_0000_0000);
    let f = r.simplified(false);
    assert!(!divides(f) && stores_number(f, 0x3fc5_5555_5555_5555));
    let infinity = 0x7ff0_0000_0000_0000;
    let greatest = infinity - 1;
    for (a, b) in [
        (ONE, 0),
        (infinity, greatest),
        (3, greatest),
        (ONE, greatest),
    ] {
        known_quotient(&mut r.f, a, b);
        assert!(divides(r.simplified(false)));
    }
}

/// Two casts of one word, to the same format or to two.
fn cast_twice(f: &mut Func, second: Float) {
    let entry = open(f, 2);
    for (format, disp) in [(Float::F64, 0), (second, 8)] {
        let dst = build::fresh(f, Class::Float);
        let cast = Inst::IntToFloat {
            f: format,
            s: Size::S64,
            dst,
            src: END,
        };
        build::push(f, cast);
        store(f, Width::W64, at(PLACE, disp), reg(dst));
    }
    done(f, entry);
}

fn casts(f: &Func) -> u32 {
    let mut count = 0;
    for k in 0..f.ninsts {
        count += matches!(f.insts[k], Inst::IntToFloat { .. }) as u32;
    }
    count
}

fn numbered(r: &mut Run) {
    cast_twice(&mut r.f, Float::F64);
    assert!(casts(r.simplified(false)) == 1);
    cast_twice(&mut r.f, Float::F32);
    assert!(casts(r.simplified(false)) == 2);
}

/// A loop that stores a quotient of two `f32`, loaded before it or in each turn.
fn stored_quotient(f: &mut Func, is_still: bool) {
    let entry = open(f, 2);
    let (x, y) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    let i = local(f);
    let (head, body, exit) = (build::label(f), build::label(f), build::label(f));
    load(f, Width::W32, x, at(PLACE, 0));
    load(f, Width::W32, y, at(PLACE, 4));
    set(f, i, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, i, reg(END)), body, exit);
    build::start(f, body);
    if !is_still {
        load(f, Width::W32, y, at(PLACE, 8));
    }
    let result = quotient(f, Float::F32, x, y);
    store(f, Width::W32, at(PLACE, 8), reg(result));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    jump(f, body, head);
    build::start(f, exit);
    done(f, exit);
}

/// The first block to which this one goes.
fn goes_back_to(f: &Func, b: usize) -> usize {
    match f.blocks[b].term {
        Term::Jump { to } => to.id as usize,
        Term::Branch { yes, no, .. } => yes.id.min(no.id) as usize,
        _ => b + 1,
    }
}

/// Whether a block between an edge that goes back and its target divides.
fn divides_in_loop(f: &Func) -> bool {
    for last in 0..f.nblocks {
        for b in goes_back_to(f, last)..last + 1 {
            let insts = f.blocks[b].insts;
            for row in insts.first..insts.first + insts.len {
                let line = f.insts[row as usize];
                if matches!(line, Inst::FloatBin { .. } | Inst::Lanes { .. }) {
                    return true;
                }
            }
        }
    }
    false
}

fn freed(r: &mut Run) {
    let before = r.lanes;
    lanes::add(&mut r.lanes, LaneOp::Float { op: FloatOp::Div }, Width::W32);
    lanes::add(&mut r.lanes, LaneOp::Each { op: BinOp::And }, Width::W32);
    stored_quotient(&mut r.f, true);
    assert!(!divides_in_loop(r.simplified(false)));
    stored_quotient(&mut r.f, false);
    assert!(divides_in_loop(r.simplified(false)));
    r.lanes = before;
}

pub fn all(r: &mut Run) {
    folded(r);
    numbered(r);
    freed(r);
}
