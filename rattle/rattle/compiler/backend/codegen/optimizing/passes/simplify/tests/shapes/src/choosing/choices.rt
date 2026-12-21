// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Choices that data decide: 0 in place of a difference, the least of a few floats, what a cast
//! reads past, and a copy that fills a vector.

use crate::lines::{
    at, bin, branch, copies, done, jump, load, local, open, selects, set, store, words,
};
use crate::{Run, floats};
use ids::{Class, FnId};
use machine::{Float, FloatUn, Size, Width};
use mid::{BinOp, Cond, FloatCond, FloatOp, Func, Inst, LaneOp, Lengths, Operand, Reg, Test, Work};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use support::run;

const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

const AREA: Reg = Reg { id: 2 };

const SUM: LaneOp = LaneOp::Each { op: BinOp::Add };

/// A loop that takes `x.saturating_sub(y)` and then tests it, where `x` is loaded in each turn or
/// computed.
fn floored(f: &mut Func, loads: bool) {
    let entry = open(f, 3);
    let (x, y, rest) = (local(f), Reg { id: 2 }, local(f));
    let (head, above, below) = (build::label(f), build::label(f), build::label(f));
    let (merge, large, small) = (build::label(f), build::label(f), build::label(f));
    let (latch, exit) = (build::label(f), build::label(f));
    jump(f, entry, head);
    build::start(f, head);
    if loads {
        load(f, Width::W64, x, at(PLACE, 0));
    } else {
        bin(f, BinOp::Xor, x, reg(PLACE), reg(END));
    }
    branch(f, head, words(Cond::Ule, y, reg(x)), above, below);
    build::start(f, above);
    bin(f, BinOp::Sub, rest, reg(x), reg(y));
    jump(f, above, merge);
    build::start(f, below);
    set(f, rest, imm(0));
    jump(f, below, merge);
    build::start(f, merge);
    branch(f, merge, words(Cond::Ugt, rest, imm(100)), large, small);
    build::start(f, large);
    store(f, Width::W64, at(PLACE, 8), imm(1));
    jump(f, large, latch);
    build::start(f, small);
    store(f, Width::W32, at(PLACE, 8), reg(rest));
    jump(f, small, latch);
    build::start(f, latch);
    bin(f, BinOp::Add, PLACE, reg(PLACE), imm(16));
    branch(f, latch, words(Cond::Ult, PLACE, reg(END)), head, exit);
    build::start(f, exit);
    done(f, exit);
}

fn floors(r: &mut Run) {
    floored(&mut r.f, true);
    assert!(selects(r.simplified(false)) == 1);
    floored(&mut r.f, false);
    assert!(selects(r.simplified(false)) == 0);
}

/// For each row of a list, the least of its first `turns` floats.
fn least_of_rows(f: &mut Func, turns: Operand) {
    let entry = open(f, 3);
    let (least, x) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    let (count, place) = (local(f), local(f));
    let (row, body, takes) = (build::label(f), build::label(f), build::label(f));
    let (latch, next, exit) = (build::label(f), build::label(f), build::label(f));
    jump(f, entry, row);
    build::start(f, row);
    load(f, Width::W64, least, at(PLACE, 0));
    set(f, count, imm(0));
    set(f, place, reg(PLACE));
    jump(f, row, body);
    build::start(f, body);
    load(f, Width::W64, x, at(place, 8));
    let test = Test::Float {
        cond: FloatCond::Lt,
        f: Float::F64,
        lhs: x,
        rhs: least,
    };
    branch(f, body, test, takes, latch);
    build::start(f, takes);
    set(f, least, reg(x));
    jump(f, takes, latch);
    build::start(f, latch);
    bin(f, BinOp::Add, place, reg(place), imm(8));
    bin(f, BinOp::Add, count, reg(count), imm(1));
    branch(f, latch, words(Cond::Ult, count, turns), body, next);
    build::start(f, next);
    store(f, Width::W64, at(PLACE, 0), reg(least));
    bin(f, BinOp::Add, PLACE, reg(PLACE), imm(64));
    branch(f, next, words(Cond::Ult, PLACE, reg(END)), row, exit);
    build::start(f, exit);
    done(f, exit);
}

fn unrolled_searches(r: &mut Run) {
    least_of_rows(&mut r.f, imm(3));
    assert!(floats::branches(r.simplified(true)).0 == 0);
    least_of_rows(&mut r.f, reg(Reg { id: 2 }));
    assert!(selects(r.simplified(true)) == 0);
}

/// The least of one float for each row, which an inner loop of `lines` more lines finds, and with
/// `two` the float beside it. With `on_lanes` the function first doubles a word of lanes.
fn least_after_loop(f: &mut Func, lines: u32, two: bool, on_lanes: bool) {
    let entry = open(f, 3);
    if on_lanes {
        let (word, dst) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
        load(f, Width::W64, word, at(END, 0));
        let (op, w, lhs, rhs) = (SUM, Width::W32, reg(word), reg(word));
        let line = Inst::Lanes {
            op,
            w,
            dst,
            lhs,
            rhs,
        };
        build::push(f, line);
        store(f, Width::W64, at(END, 0), reg(dst));
    }
    let (beside, y) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    load(f, Width::W64, beside, at(PLACE, 8));
    let (least, x) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    let (place, sum, word) = (local(f), local(f), local(f));
    let (row, body, found) = (build::label(f), build::label(f), build::label(f));
    let (takes, next, exit) = (build::label(f), build::label(f), build::label(f));
    load(f, Width::W64, least, at(PLACE, 0));
    jump(f, entry, row);
    build::start(f, row);
    set(f, place, reg(PLACE));
    set(f, sum, imm(0));
    jump(f, row, body);
    build::start(f, body);
    load(f, Width::W64, word, at(place, 0));
    for _ in 0..lines {
        bin(f, BinOp::Mul, sum, reg(sum), reg(word));
    }
    bin(f, BinOp::Add, sum, reg(sum), reg(word));
    bin(f, BinOp::Add, place, reg(place), imm(8));
    branch(f, body, words(Cond::Ne, word, imm(0)), body, found);
    build::start(f, found);
    load(f, Width::W64, x, at(sum, 0));
    load(f, Width::W64, y, at(sum, 8));
    let test = Test::Float {
        cond: FloatCond::Lt,
        f: Float::F64,
        lhs: x,
        rhs: least,
    };
    branch(f, found, test, takes, next);
    build::start(f, takes);
    set(f, least, reg(x));
    if two {
        set(f, beside, reg(y));
    }
    jump(f, takes, next);
    build::start(f, next);
    bin(f, BinOp::Add, PLACE, reg(PLACE), imm(64));
    branch(f, next, words(Cond::Ult, PLACE, reg(END)), row, exit);
    build::start(f, exit);
    store(f, Width::W64, at(PLACE, 0), reg(least));
    store(f, Width::W64, at(PLACE, 8), reg(beside));
    done(f, exit);
}

/// A long inner loop hides the wait for a select, and a short one does not. Two floats beside lanes
/// may be the words of one vector.
fn hidden_choices(r: &mut Run) {
    lanes::add(&mut r.lanes, SUM, Width::W32);
    least_after_loop(&mut r.f, 12, false, false);
    assert!(selects(r.simplified(false)) == 1);
    least_after_loop(&mut r.f, 1, false, false);
    assert!(selects(r.simplified(false)) == 0);
    least_after_loop(&mut r.f, 12, false, true);
    assert!(selects(r.simplified(false)) == 1);
    least_after_loop(&mut r.f, 12, true, true);
    assert!(selects(r.simplified(false)) == 0);
    least_after_loop(&mut r.f, 12, true, false);
    assert!(selects(r.simplified(false)) == 2);
    r.lanes = lanes::NONE;
}

/// A cast of a float that was rounded, and to which a float with these bits was then added.
fn cast(f: &mut Func, rounding: FloatUn, added: u64) {
    let entry = open(f, 1);
    let (x, whole) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    let (number, sum) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    load(f, Width::W64, x, at(PLACE, 0));
    set(f, number, imm(added));
    for (op, dst, lhs, rhs) in [
        (FloatOp::Of { op: rounding }, whole, x, x),
        (FloatOp::Add, sum, whole, number),
    ] {
        let line = Inst::FloatBin {
            op,
            f: Float::F64,
            dst,
            lhs,
            rhs,
        };
        build::push(f, line);
    }
    let dst = local(f);
    let line = Inst::FloatToInt {
        f: Float::F64,
        s: Size::S64,
        dst,
        src: sum,
    };
    build::push(f, line);
    store(f, Width::W64, at(PLACE, 8), reg(dst));
    done(f, entry);
}

fn float_lines(f: &Func) -> u32 {
    let mut count = 0;
    for k in 0..f.ninsts {
        if let Inst::FloatBin { .. } = f.insts[k] {
            count += 1;
        }
    }
    count
}

const ONE: u64 = 0x3ff0_0000_0000_0000;

fn casts(r: &mut Run) {
    for (rounding, added, lines) in [
        (FloatUn::Trunc, 0, 0),
        (FloatUn::Floor, 0, 1),
        (FloatUn::Trunc, ONE, 2),
    ] {
        cast(&mut r.f, rounding, added);
        assert!(float_lines(r.simplified(false)) == lines);
    }
}

/// The first 16 bytes of the rest of a row, or fewer where it ends, through an area that is cleared
/// first, as a load of a slice's first lanes has them. `most` bounds the copy's length, and with
/// `calls` the block that copies makes a call.
fn filled(f: &mut Func, most: u64, calls: bool) {
    let entry = open(f, 3);
    let (body, short, whole) = (build::label(f), build::label(f), build::label(f));
    let (join, exit) = (build::label(f), build::label(f));
    let (left, count, x, y) = (local(f), local(f), local(f), local(f));
    jump(f, entry, body);
    build::start(f, body);
    bin(f, BinOp::Sub, left, reg(END), reg(PLACE));
    branch(f, body, words(Cond::Ult, left, imm(16)), short, whole);
    build::start(f, short);
    set(f, count, reg(left));
    jump(f, short, join);
    build::start(f, whole);
    set(f, count, imm(16));
    jump(f, whole, join);
    build::start(f, join);
    store(f, Width::W64, at(AREA, 0), imm(0));
    store(f, Width::W64, at(AREA, 8), imm(0));
    let within = Lengths {
        work: Work::Move,
        least: 0,
        most,
    };
    build::push(
        f,
        Inst::Bulk {
            dst: AREA,
            src: PLACE,
            len: count,
            within,
        },
    );
    if calls {
        let call = Inst::Call {
            callee: FnId { id: 1 },
            args: run::EMPTY,
            results: run::EMPTY,
        };
        build::push(f, call);
    }
    load(f, Width::W64, x, at(AREA, 0));
    load(f, Width::W64, y, at(AREA, 8));
    store(f, Width::W64, at(PLACE, 0), reg(y));
    store(f, Width::W64, at(PLACE, 8), reg(x));
    bin(f, BinOp::Add, PLACE, reg(PLACE), imm(16));
    branch(f, join, words(Cond::Ult, PLACE, reg(END)), body, exit);
    build::start(f, exit);
    done(f, exit);
}

/// How many lines copy a length in a register, and how many a known length.
fn copying_lines(f: &Func) -> (u32, u32) {
    let mut bulks = 0;
    for k in 0..f.ninsts {
        if let Inst::Bulk { .. } = f.insts[k] {
            bulks += 1;
        }
    }
    (bulks, copies(f))
}

/// The arm that copies a whole vector gets a copy of its own, and the copy there has a known
/// length. A longer copy, or a block with a call, stays one block.
fn filled_vectors(r: &mut Run) {
    filled(&mut r.f, 16, false);
    assert!(copying_lines(r.simplified(false)) == (1, 1));
    filled(&mut r.f, 128, false);
    assert!(copying_lines(r.simplified(false)) == (1, 0));
    filled(&mut r.f, 16, true);
    assert!(copying_lines(r.simplified(false)) == (1, 0));
}

pub fn all(r: &mut Run) {
    let before = r.lanes;
    r.lanes = lanes::NONE;
    filled_vectors(r);
    floors(r);
    unrolled_searches(r);
    hidden_choices(r);
    casts(r);
    r.lanes = before;
}
