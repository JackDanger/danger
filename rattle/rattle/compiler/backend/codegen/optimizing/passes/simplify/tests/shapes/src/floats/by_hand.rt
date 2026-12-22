// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operations on floats that code does a lane at a time.

use crate::Run;
use crate::floats::{PLACE, added, lines_on_lanes, loaded, packing};
use crate::lines::{at, bin, done, load, local, open, set, store};
use ids::Class;
use machine::{Float, FloatUn, Width};
use mid::{BinOp, FloatOp, Func, Inst, LaneOp, Reg, VectorOp};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};

/// The low or high lane of a word, through a general register, as a float. A high lane may pass
/// through a mask that keeps it.
fn lane_of(f: &mut Func, word: Reg, high: bool, masked: bool) -> Reg {
    let (whole, part) = (local(f), local(f));
    let bits = build::fresh(f, Class::Float);
    set(f, whole, reg(word));
    if high {
        let mut kept = whole;
        if masked {
            kept = local(f);
            bin(f, BinOp::And, kept, reg(whole), imm(0xFFFF_FFFF_0000_0000));
        }
        bin(f, BinOp::Shr, part, reg(kept), imm(32));
    } else {
        let from = Width::W32;
        build::push(
            f,
            Inst::Zext {
                from,
                dst: part,
                src: whole,
            },
        );
    }
    set(f, bits, reg(part));
    bits
}

/// The sum of a lane of two words, in a general register.
pub fn lane_sum(f: &mut Func, x: Reg, y: Reg, high: bool, masked: bool) -> Reg {
    let (lhs, rhs) = (lane_of(f, x, high, masked), lane_of(f, y, high, masked));
    let (dst, sum) = (build::fresh(f, Class::Float), local(f));
    let op = FloatOp::Add;
    let added = Inst::FloatBin {
        op,
        f: Float::F32,
        dst,
        lhs,
        rhs,
    };
    build::push(f, added);
    set(f, sum, reg(dst));
    sum
}

/// Two words added a lane at a time, and the two sums joined in a word. With `third` the high
/// lanes come from another pair of words.
pub fn by_hand(f: &mut Func, masked: bool, third: bool) {
    let entry = open(f, 1);
    let (x, y, z) = (loaded(f, 0), loaded(f, 8), loaded(f, 24));
    let low = lane_sum(f, x, y, false, false);
    let high = lane_sum(f, x, if third { z } else { y }, true, masked);
    let (up, word) = (local(f), local(f));
    let dst = build::fresh(f, Class::Float);
    bin(f, BinOp::Shl, up, reg(high), imm(32));
    bin(f, BinOp::Or, word, reg(low), reg(up));
    set(f, dst, reg(word));
    store(f, Width::W64, at(PLACE, 16), reg(dst));
    done(f, entry);
}

/// A float of 32 bits from memory.
pub fn single(f: &mut Func, disp: i32) -> Reg {
    let x = build::fresh(f, Class::Float);
    load(f, Width::W32, x, at(PLACE, disp));
    x
}

/// The root of a float of 32 bits, in a general register.
fn root_of(f: &mut Func, x: Reg) -> Reg {
    let (dst, root) = (build::fresh(f, Class::Float), local(f));
    let op = FloatOp::Of { op: FloatUn::Sqrt };
    let rooted = Inst::FloatBin {
        op,
        f: Float::F32,
        dst,
        lhs: x,
        rhs: x,
    };
    build::push(f, rooted);
    set(f, root, reg(dst));
    root
}

/// The roots of two floats, joined in a word that goes to memory by a vector register.
fn store_roots(f: &mut Func, low: Reg, high: Reg) {
    let (low, high) = (root_of(f, low), root_of(f, high));
    let (up, word) = (local(f), local(f));
    let dst = build::fresh(f, Class::Float);
    bin(f, BinOp::Shl, up, reg(high), imm(32));
    bin(f, BinOp::Or, word, reg(low), reg(up));
    set(f, dst, reg(word));
    store(f, Width::W64, at(PLACE, 16), reg(dst));
}

/// The roots of two floats that were loaded one by one, beside a load of the word that holds both.
pub fn roots_of_loads(f: &mut Func) {
    let entry = open(f, 1);
    let (low, high) = (single(f, 0), single(f, 4));
    let word = loaded(f, 0);
    store_roots(f, low, high);
    store(f, Width::W64, at(PLACE, 24), reg(word));
    done(f, entry);
}

/// The roots of the two lanes of a word, which lines took from it.
pub fn roots_of_lines(f: &mut Func) {
    let entry = open(f, 1);
    let word = reg(loaded(f, 0));
    let (low, high) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    let zip = LaneOp::Vector {
        op: VectorOp::ZipLow,
    };
    let shift = LaneOp::Vector { op: VectorOp::Shr };
    build::push(
        f,
        Inst::Lanes {
            op: zip,
            w: Width::W32,
            dst: low,
            lhs: word,
            rhs: imm(0),
        },
    );
    build::push(
        f,
        Inst::Lanes {
            op: shift,
            w: Width::W64,
            dst: high,
            lhs: word,
            rhs: imm(32),
        },
    );
    store_roots(f, low, high);
    done(f, entry);
}

/// The sum of the two lanes of a word, each of which went through a general register.
pub fn sum_of_lanes(f: &mut Func) {
    let entry = open(f, 1);
    let word = loaded(f, 0);
    let (lhs, rhs) = (
        lane_of(f, word, false, false),
        lane_of(f, word, true, false),
    );
    let dst = build::fresh(f, Class::Float);
    let op = FloatOp::Add;
    let added = Inst::FloatBin {
        op,
        f: Float::F32,
        dst,
        lhs,
        rhs,
    };
    build::push(f, added);
    store(f, Width::W32, at(PLACE, 16), reg(dst));
    done(f, entry);
}

/// An operation on the one double of a loaded word.
pub fn of_loaded(f: &mut Func, op: FloatOp) {
    let entry = open(f, 1);
    let x = loaded(f, 0);
    let dst = build::fresh(f, Class::Float);
    build::push(
        f,
        Inst::FloatBin {
            op,
            f: Float::F64,
            dst,
            lhs: x,
            rhs: x,
        },
    );
    store(f, Width::W64, at(PLACE, 16), reg(dst));
    done(f, entry);
}

/// Lines on lanes of floats, and operations on one float.
pub fn float_lines(f: &Func) -> (u32, u32) {
    let (mut lines, mut alone) = (0, 0);
    for k in 0..f.ninsts {
        match f.insts[k] {
            Inst::Lanes {
                op: LaneOp::Float { .. },
                ..
            } => lines += 1,
            Inst::FloatBin { .. } => alone += 1,
            _ => {}
        }
    }
    (lines, alone)
}

/// The low lane of a loaded word, with 0 above it.
fn cleared(f: &mut Func, disp: i32) -> Reg {
    let lhs = reg(loaded(f, disp));
    let dst = build::fresh(f, Class::Float);
    let op = LaneOp::Vector {
        op: VectorOp::ZipLow,
    };
    let w = Width::W32;
    let rhs = imm(0);
    build::push(
        f,
        Inst::Lanes {
            op,
            w,
            dst,
            lhs,
            rhs,
        },
    );
    dst
}

pub fn on_singles(f: &mut Func, op: FloatOp, lhs: Reg, rhs: Reg) -> Reg {
    let dst = build::fresh(f, Class::Float);
    let single = Float::F32;
    build::push(
        f,
        Inst::FloatBin {
            op,
            f: single,
            dst,
            lhs,
            rhs,
        },
    );
    dst
}

/// Four lanes added in pairs, and `last` of the two sums.
fn sum_in_pairs(f: &mut Func, last: FloatOp) {
    let entry = open(f, 1);
    let (a, b) = (cleared(f, 0), cleared(f, 8));
    let (c, d) = (cleared(f, 16), cleared(f, 24));
    let (low, high) = (
        on_singles(f, FloatOp::Add, a, b),
        on_singles(f, FloatOp::Add, c, d),
    );
    let sum = on_singles(f, last, low, high);
    store(f, Width::W64, at(PLACE, 32), reg(sum));
    done(f, entry);
}

fn stored_lane(f: &mut Func, width: Width) {
    let entry = open(f, 1);
    let x = cleared(f, 0);
    store(f, width, at(PLACE, 16), reg(x));
    done(f, entry);
}

fn spread_lane(f: &mut Func) {
    let entry = open(f, 1);
    let x = reg(cleared(f, 0));
    let dst = build::fresh(f, Class::Float);
    let op = LaneOp::Pick { low: 0, high: 0 };
    let w = Width::W32;
    build::push(
        f,
        Inst::Lanes {
            op,
            w,
            dst,
            lhs: x,
            rhs: x,
        },
    );
    store(f, Width::W64, at(PLACE, 16), reg(dst));
    done(f, entry);
}

/// The product of a lane and a float from memory, the lane first or second.
fn lane_product(f: &mut Func, first: bool) {
    let entry = open(f, 1);
    let (x, y) = (cleared(f, 0), single(f, 8));
    let (lhs, rhs) = if first { (x, y) } else { (y, x) };
    let product = on_singles(f, FloatOp::Mul, lhs, rhs);
    store(f, Width::W32, at(PLACE, 16), reg(product));
    done(f, entry);
}

fn zips(f: &Func) -> u32 {
    let mut count = 0;
    for k in 0..f.ninsts {
        if let Inst::Lanes {
            op: LaneOp::Vector {
                op: VectorOp::ZipLow,
            },
            ..
        } = f.insts[k]
        {
            count += 1;
        }
    }
    count
}

/// A sum of lanes that zips cleared has one zip at its end. What reads the low lane alone reads the
/// word: a store of 32 bits, a splat and a product that is stored so. A store of 64 bits reads the
/// zip. The caller's set of lines has the zip and the sum.
fn cleared_lanes(r: &mut Run) {
    lanes::add(&mut r.lanes, LaneOp::Pick { low: 0, high: 0 }, Width::W32);
    lanes::add(&mut r.lanes, LaneOp::Float { op: FloatOp::Sub }, Width::W32);
    sum_in_pairs(&mut r.f, FloatOp::Add);
    let f = r.simplified(false);
    assert!(zips(f) == 1 && float_lines(f) == (3, 0));
    sum_in_pairs(&mut r.f, FloatOp::Sub);
    let f = r.simplified(false);
    assert!(zips(f) == 1 && float_lines(f) == (3, 0));
    stored_lane(&mut r.f, Width::W32);
    assert!(zips(r.simplified(false)) == 0);
    stored_lane(&mut r.f, Width::W64);
    assert!(zips(r.simplified(false)) == 1);
    spread_lane(&mut r.f);
    assert!(zips(r.simplified(false)) == 0);
    lane_product(&mut r.f, false);
    assert!(zips(r.simplified(false)) == 0);
    lane_product(&mut r.f, true);
    assert!(zips(r.simplified(false)) == 0);
}

/// Lanes added one by one, and joined in a word, are one line, also past a mask. High lanes of
/// another pair are one line on a pick. A rounding of a loaded word is a line, and its root stays.
/// Roots of its lanes
/// are a line, whether loads or lines brought them, and a lane that goes back to a vector register
/// is a line on the word.
pub fn lanes_by_hand(r: &mut Run) {
    let before = r.lanes;
    let (floor, root) = (
        FloatOp::Of { op: FloatUn::Floor },
        FloatOp::Of { op: FloatUn::Sqrt },
    );
    lanes::add(&mut r.lanes, LaneOp::Pick { low: 0, high: 2 }, Width::W32);
    lanes::add(&mut r.lanes, LaneOp::Float { op: FloatOp::Add }, Width::W32);
    lanes::add(&mut r.lanes, LaneOp::Float { op: floor }, Width::W64);
    lanes::add(&mut r.lanes, LaneOp::Float { op: root }, Width::W64);
    by_hand(&mut r.f, false, false);
    assert!(float_lines(r.simplified(false)) == (1, 0));
    by_hand(&mut r.f, true, false);
    assert!(float_lines(r.simplified(false)) == (1, 0));
    by_hand(&mut r.f, false, true);
    assert!(float_lines(r.simplified(false)) == (1, 0));
    of_loaded(&mut r.f, floor);
    assert!(float_lines(r.simplified(false)) == (1, 0));
    of_loaded(&mut r.f, root);
    assert!(float_lines(r.simplified(false)) == (0, 1));
    lanes::add(&mut r.lanes, LaneOp::Float { op: root }, Width::W32);
    roots_of_loads(&mut r.f);
    assert!(float_lines(r.simplified(false)) == (1, 0));
    let zip = LaneOp::Vector {
        op: VectorOp::ZipLow,
    };
    lanes::add(&mut r.lanes, zip, Width::W32);
    lanes::add(
        &mut r.lanes,
        LaneOp::Vector { op: VectorOp::Shr },
        Width::W64,
    );
    roots_of_lines(&mut r.f);
    assert!(float_lines(r.simplified(false)) == (1, 0));
    sum_of_lanes(&mut r.f);
    assert!(lines_on_lanes(r.simplified(false)) == 2);
    cleared_lanes(r);
    packing::cases(r);
    r.lanes = before;
}
