// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bits of two floats joined, a choice of floats by a test of integers, and a quotient that a
//! branch passes by.

use crate::Run;
use crate::floats::{PLACE, loaded};
use crate::lines::{
    at, bin, branch, branches, done, jump, load, local, open, selects, set, store, words,
};
use ids::Class;
use machine::{Float, Size, Width};
use mid::{BinOp, Cond, FloatCond, FloatOp, Func, Inst, LaneOp, Reg, Test, VectorOp};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};

const END: Reg = Reg { id: 1 };

fn apply(f: &mut Func, op: FloatOp, format: Float, dst: Reg, lhs: Reg, rhs: Reg) {
    let line = Inst::FloatBin {
        op,
        f: format,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
}

fn doubled(f: &mut Func, x: Reg) -> Reg {
    let dst = build::fresh(f, Class::Float);
    apply(f, FloatOp::Add, Float::F64, dst, x, x);
    dst
}

/// A sum, and its bits under the mask.
fn masked(f: &mut Func, disp: i32, mask: u64) -> (Reg, Reg) {
    let item = loaded(f, disp);
    let (sum, bits) = (doubled(f, item), local(f));
    set(f, bits, reg(sum));
    bin(f, BinOp::And, bits, reg(bits), imm(mask));
    (sum, bits)
}

/// The bits of one sum under `kept` and of another under `taken`, as a float again.
fn joined(f: &mut Func, s: Size, kept: u64, taken: u64) {
    let entry = open(f, 1);
    let (first, second) = (masked(f, 0, kept).1, masked(f, 8, taken).1);
    let (dst, back) = (local(f), build::fresh(f, Class::Float));
    let line = Inst::Bin {
        op: BinOp::Or,
        s,
        dst,
        lhs: reg(first),
        rhs: reg(second),
    };
    build::push(f, line);
    set(f, back, reg(dst));
    let result = doubled(f, back);
    store(f, Width::W64, at(PLACE, 16), reg(result));
    done(f, entry);
}

fn works_on_numbers(f: &Func) -> bool {
    for row in 0..f.ninsts {
        if let Inst::Bin { .. } = f.insts[row] {
            return true;
        }
    }
    false
}

/// Two `f32` that lie side by side, joined to a word and multiplied on lanes.
fn packed(f: &mut Func) {
    let entry = open(f, 1);
    let (low, high) = (local(f), local(f));
    for (bits, disp) in [(low, 0), (high, 4)] {
        let item = build::fresh(f, Class::Float);
        load(f, Width::W32, item, at(PLACE, disp));
        set(f, bits, reg(item));
    }
    bin(f, BinOp::Shl, high, reg(high), imm(32));
    bin(f, BinOp::Or, low, reg(low), reg(high));
    let (both, dst) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    set(f, both, reg(low));
    let line = Inst::Lanes {
        op: LaneOp::Float { op: FloatOp::Mul },
        w: Width::W32,
        dst,
        lhs: reg(both),
        rhs: reg(both),
    };
    build::push(f, line);
    store(f, Width::W64, at(PLACE, 16), reg(dst));
    done(f, entry);
}

fn joins_lanes(f: &Func) -> bool {
    for row in 0..f.ninsts {
        if let Inst::Lanes {
            op: LaneOp::Each { op: BinOp::Or },
            ..
        } = f.insts[row]
        {
            return true;
        }
    }
    false
}

/// One of two sums, by a test of their bits under the mask.
fn picked(f: &mut Func, cond: Cond, mask: u64) {
    let entry = open(f, 1);
    let ((x, below), (y, above)) = (masked(f, 0, mask), masked(f, 8, mask));
    let test = words(cond, below, reg(above));
    let (dst, yes, no) = (build::fresh(f, Class::Float), reg(x), reg(y));
    build::push(f, Inst::Select { test, dst, yes, no });
    let result = doubled(f, dst);
    store(f, Width::W64, at(PLACE, 16), reg(result));
    done(f, entry);
}

/// A sum or its double, by the bits of another sum from this place up.
fn signed(f: &mut Func, cond: Cond, place: u64) {
    let entry = open(f, 1);
    let ((x, _), (_, top)) = (masked(f, 0, !1), masked(f, 8, !1));
    bin(f, BinOp::Shr, top, reg(top), imm(place));
    let test = words(cond, top, imm(0));
    let (twice, dst) = (doubled(f, x), build::fresh(f, Class::Float));
    let (yes, no) = (reg(x), reg(twice));
    build::push(f, Inst::Select { test, dst, yes, no });
    let result = doubled(f, dst);
    store(f, Width::W64, at(PLACE, 16), reg(result));
    done(f, entry);
}

/// Applies the operation to each `f32` of a list that is above the first.
fn applied(f: &mut Func, op: FloatOp) {
    let entry = open(f, 2);
    let (first, item) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    let (head, arm) = (build::label(f), build::label(f));
    let (latch, exit) = (build::label(f), build::label(f));
    load(f, Width::W32, first, at(PLACE, 0));
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W32, item, at(PLACE, 4));
    let test = Test::Float {
        cond: FloatCond::Lt,
        f: Float::F32,
        lhs: first,
        rhs: item,
    };
    branch(f, head, test, arm, latch);
    build::start(f, arm);
    apply(f, op, Float::F32, item, item, first);
    jump(f, arm, latch);
    build::start(f, latch);
    store(f, Width::W32, at(PLACE, 4), reg(item));
    bin(f, BinOp::Add, PLACE, reg(PLACE), imm(4));
    branch(f, latch, words(Cond::Ult, PLACE, reg(END)), head, exit);
    build::start(f, exit);
    done(f, exit);
}

const TOP: u64 = 1 << 63;

/// An operation on 32 bits cuts a word with higher bits, and lanes order words by their signs.
pub fn cases(r: &mut Run) {
    let before = r.lanes;
    for w in [Width::W32, Width::W64] {
        for op in [BinOp::And, BinOp::Or] {
            lanes::add(&mut r.lanes, LaneOp::Each { op }, w);
        }
        for cond in [Cond::Eq, Cond::Sgt] {
            lanes::add(&mut r.lanes, LaneOp::Test { cond }, w);
        }
        let op = VectorOp::AndNot;
        lanes::add(&mut r.lanes, LaneOp::Vector { op }, w);
    }
    for op in [FloatOp::Mul, FloatOp::Div] {
        lanes::add(&mut r.lanes, LaneOp::Float { op }, Width::W32);
    }
    for (s, kept, taken, stays) in [
        (Size::S64, !TOP, TOP, false),
        (Size::S32, 0x7fff_ffff, 1 << 31, false),
        (Size::S32, !TOP, 1 << 31, true),
    ] {
        joined(&mut r.f, s, kept, taken);
        assert!(works_on_numbers(r.simplified(false)) == stays);
    }
    for (cond, mask, left) in [
        (Cond::Ult, !TOP, 0),
        (Cond::Uge, !TOP, 0),
        (Cond::Ne, 1, 0),
        (Cond::Slt, !1, 0),
        (Cond::Ult, !1, 1),
    ] {
        picked(&mut r.f, cond, mask);
        assert!(selects(r.simplified(false)) == left);
    }
    for (cond, place, shifts) in [
        (Cond::Ne, 63, false),
        (Cond::Eq, 63, false),
        (Cond::Ne, 62, true),
    ] {
        signed(&mut r.f, cond, place);
        assert!(works_on_numbers(r.simplified(false)) == shifts);
    }
    packed(&mut r.f);
    assert!(!joins_lanes(r.simplified(false)));
    applied(&mut r.f, FloatOp::Mul);
    assert!(branches(r.simplified(false)) == 1);
    applied(&mut r.f, FloatOp::Div);
    assert!(branches(r.simplified(false)) == 2);
    r.lanes = before;
}
