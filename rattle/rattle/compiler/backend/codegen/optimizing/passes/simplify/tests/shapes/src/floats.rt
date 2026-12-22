// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A choice between floats on two joined tests or with a number, an operation on the bits of a
//! float, and a load of those bits.
pub mod both;
pub mod by_hand;
pub mod halved;
pub mod loose;
pub mod moved;
pub mod numbered;
pub mod packing;
pub mod quotients;
pub mod signs;

use crate::Run;
use crate::lines::{at, bin, branch, done, give, jump, load, local, open, set, store, words};
use ids::Class;
use machine::{Float, Size, Width};
use mid::{BinOp, Cond, FloatCond, FloatOp, Func, Inst, LaneOp, Operand, Reg, Term, Test};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};

pub const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

pub fn loaded(f: &mut Func, disp: i32) -> Reg {
    let x = build::fresh(f, Class::Float);
    load(f, Width::W64, x, at(PLACE, disp));
    x
}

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

fn added(f: &mut Func, lhs: Reg, rhs: Reg) -> Reg {
    let dst = build::fresh(f, Class::Float);
    let sum = Inst::FloatBin {
        op: FloatOp::Add,
        f: Float::F64,
        dst,
        lhs,
        rhs,
    };
    build::push(f, sum);
    dst
}

fn doubled(f: &mut Func, x: Reg) -> Reg {
    added(f, x, x)
}

/// `x` where `x <= y` and `y != y`, joined by `op`, hold, and else `y`.
pub fn chosen(f: &mut Func, op: BinOp) {
    let entry = open(f, 1);
    let (x, y) = (loaded(f, 0), loaded(f, 8));
    let (below, unordered) = (flag(f, FloatCond::Le, x, y), flag(f, FloatCond::Ne, y, y));
    let (joined, dst) = (local(f), build::fresh(f, Class::Float));
    bin(f, op, joined, reg(below), reg(unordered));
    let test = words(Cond::Ne, joined, imm(0));
    let (yes, no) = (reg(x), reg(y));
    build::push(f, Inst::Select { test, dst, yes, no });
    let sum = doubled(f, dst);
    store(f, Width::W64, at(PLACE, 16), reg(sum));
    done(f, entry);
}

/// One of two floats, by a test of the low bits of a word against `most`.
pub fn picked(f: &mut Func, most: u64) {
    let entry = open(f, 1);
    let (x, y) = (loaded(f, 0), loaded(f, 8));
    let (low, dst) = (local(f), build::fresh(f, Class::Float));
    bin(f, BinOp::And, low, reg(PLACE), imm(7));
    let test = words(Cond::Ule, low, imm(most));
    let (yes, no) = (reg(x), reg(y));
    build::push(f, Inst::Select { test, dst, yes, no });
    let sum = doubled(f, dst);
    store(f, Width::W64, at(PLACE, 16), reg(sum));
    done(f, entry);
}

/// A float divided by the one with these bits.
pub fn divided(f: &mut Func, format: Float, bits: u64) {
    let entry = open(f, 1);
    let (lhs, rhs, dst) = (
        build::fresh(f, Class::Float),
        build::fresh(f, Class::Float),
        build::fresh(f, Class::Float),
    );
    load(f, Width::W32, lhs, at(PLACE, 0));
    set(f, rhs, imm(bits));
    let quotient = Inst::FloatBin {
        op: FloatOp::Div,
        f: format,
        dst,
        lhs,
        rhs,
    };
    build::push(f, quotient);
    store(f, Width::W64, at(PLACE, 8), reg(dst));
    done(f, entry);
}

pub fn divides(f: &Func) -> bool {
    for k in 0..f.ninsts {
        if let Inst::FloatBin {
            op: FloatOp::Div,
            ..
        } = f.insts[k]
        {
            return true;
        }
    }
    false
}

/// A word that holds this number, made a float of this format at this size.
fn made(f: &mut Func, format: Float, s: Size, number: u64) {
    let entry = open(f, 1);
    let (src, dst) = (local(f), build::fresh(f, Class::Float));
    set(f, src, imm(number));
    let float = Inst::IntToFloat {
        f: format,
        s,
        dst,
        src,
    };
    build::push(f, float);
    store(f, Width::W64, at(PLACE, 8), reg(dst));
    done(f, entry);
}

fn makes(f: &Func) -> bool {
    for k in 0..f.ninsts {
        if let Inst::IntToFloat { .. } = f.insts[k] {
            return true;
        }
    }
    false
}

/// A number below 2 ^ 24 made a float becomes a move, and the line stays from 2 ^ 24 up.
pub fn whole_numbers(r: &mut Run) {
    for (format, s, number, stays) in [
        (Float::F32, Size::S64, 127, false),
        (Float::F64, Size::S64, 127, false),
        (Float::F32, Size::S32, 127, false),
        (Float::F64, Size::S32, 0, false),
        (Float::F32, Size::S64, (1 << 24) - 1, false),
        (Float::F32, Size::S64, 1 << 24, true),
        (Float::F64, Size::S64, 1 << 24, true),
        (Float::F64, Size::S32, 1 << 32, true),
    ] {
        made(&mut r.f, format, s, number);
        assert!(makes(r.simplified(false)) == stays);
    }
}

/// The bits of 100.0.
const BOUND: u64 = 0x4059_0000_0000_0000;

/// Raises each float of a list to a bound.
pub fn raised(f: &mut Func) {
    let entry = open(f, 2);
    let (body, exit) = (build::label(f), build::label(f));
    let (bound, dst) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    set(f, bound, imm(BOUND));
    jump(f, entry, body);
    build::start(f, body);
    let x = loaded(f, 0);
    let test = Test::Float {
        cond: FloatCond::Lt,
        f: Float::F64,
        lhs: x,
        rhs: bound,
    };
    let (yes, no) = (imm(BOUND), reg(x));
    build::push(f, Inst::Select { test, dst, yes, no });
    let sum = doubled(f, dst);
    store(f, Width::W64, at(PLACE, 0), reg(sum));
    bin(f, BinOp::Add, PLACE, reg(PLACE), imm(8));
    branch(f, body, words(Cond::Ult, PLACE, reg(END)), body, exit);
    build::start(f, exit);
    done(f, exit);
}

/// Stores the outcome of a test of two numbers.
fn compared(f: &mut Func, cond: FloatCond, format: Float, first: u64, second: u64) {
    let entry = open(f, 1);
    let (a, b) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    set(f, a, imm(first));
    set(f, b, imm(second));
    let outcome = local(f);
    let test = Test::Float {
        cond,
        f: format,
        lhs: a,
        rhs: b,
    };
    build::push(f, Inst::Set { test, dst: outcome });
    store(f, Width::W8, at(PLACE, 0), reg(outcome));
    done(f, entry);
}

fn stores(f: &Func, number: u64) -> bool {
    for row in 0..f.ninsts {
        if let Inst::Store {
            src: Operand::Imm { bits },
            ..
        } = f.insts[row]
        {
            return bits == number;
        }
    }
    false
}

pub fn tests_of_numbers(r: &mut Run) {
    for (cond, a, b, holds) in [
        (FloatCond::Lt, -1.0, f64::INFINITY, 1),
        (FloatCond::Eq, -0.0, 0.0, 1),
        (FloatCond::Lt, 1.0, 1.0, 0),
        (FloatCond::Lt, f64::NAN, 1.0, 0),
        (FloatCond::Le, 1.0, 1.0, 1),
        (FloatCond::Le, f64::NAN, 1.0, 0),
        (FloatCond::Ne, 2.0, 2.0, 0),
        (FloatCond::Ne, f64::NAN, f64::NAN, 1),
    ] {
        compared(&mut r.f, cond, Float::F64, f64::to_bits(a), f64::to_bits(b));
        assert!(stores(r.simplified(false), holds));
    }
    compared(&mut r.f, FloatCond::Eq, Float::F64, 1, 0);
    assert!(!stores(r.simplified(false), 0));
    // The bits above a single's 32 do not count.
    let one = 0x3F80_0000;
    compared(&mut r.f, FloatCond::Eq, Float::F32, 1 << 40 | one, one);
    assert!(stores(r.simplified(false), 1));
}

/// An `f32` held between two others.
pub fn clamped(f: &mut Func) {
    let entry = open(f, 1);
    let mut held = [PLACE; 3];
    for k in 0..3 {
        held[k] = build::fresh(f, Class::Float);
        load(f, Width::W32, held[k], at(PLACE, 4 * k as i32));
    }
    let mut x = held[0];
    for (lhs, rhs) in [(1, 0), (0, 2)] {
        held[0] = x;
        let test = Test::Float {
            cond: FloatCond::Lt,
            f: Float::F32,
            lhs: held[lhs],
            rhs: held[rhs],
        };
        let dst = build::fresh(f, Class::Float);
        let (yes, no) = (reg(x), reg(held[lhs + rhs]));
        build::push(f, Inst::Select { test, dst, yes, no });
        x = dst;
    }
    store(f, Width::W32, at(PLACE, 0), reg(x));
    done(f, entry);
}

/// Keeps the greatest float of a list, as `max` does where the flags are joined by `Or`.
pub fn greatest(f: &mut Func, op: BinOp) {
    let entry = open(f, 2);
    let (body, takes) = (build::label(f), build::label(f));
    let (latch, exit) = (build::label(f), build::label(f));
    let (most, joined) = (loaded(f, 0), local(f));
    jump(f, entry, body);
    build::start(f, body);
    let x = loaded(f, 8);
    let (below, unordered) = (
        flag(f, FloatCond::Le, x, most),
        flag(f, FloatCond::Ne, x, x),
    );
    bin(f, op, joined, reg(unordered), reg(below));
    branch(f, body, words(Cond::Ne, joined, imm(0)), latch, takes);
    build::start(f, takes);
    set(f, most, reg(x));
    jump(f, takes, latch);
    build::start(f, latch);
    bin(f, BinOp::Add, PLACE, reg(PLACE), imm(8));
    branch(f, latch, words(Cond::Ult, PLACE, reg(END)), body, exit);
    build::start(f, exit);
    store(f, Width::W64, at(PLACE, 0), reg(most));
    done(f, exit);
}

/// How many branches test floats, and whether one in a block with lines compares two floats.
pub fn branches(f: &Func) -> (u32, bool) {
    let (mut count, mut two_first) = (0, false);
    for b in 0..f.nblocks {
        let block = f.blocks[b];
        if let Term::Branch {
            test: Test::Float { lhs, rhs, .. },
            ..
        } = block.term
        {
            count += 1;
            two_first |= block.insts.len > 0 && lhs.id != rhs.id;
        }
    }
    (count, two_first)
}

/// Whether each select picks between vector registers.
pub fn picks_floats(f: &Func) -> bool {
    for k in 0..f.ninsts {
        if let Inst::Select { yes, no, .. } = f.insts[k] {
            for side in [yes, no] {
                let Operand::Reg { reg } = side else {
                    return false;
                };
                if f.classes[reg.id as usize] != Class::Float {
                    return false;
                }
            }
        }
    }
    true
}

/// `op` of the bits of a sum and the top bit at the size, as a float again.
pub fn signed(f: &mut Func, op: BinOp, s: Size) {
    let entry = open(f, 1);
    let x = loaded(f, 0);
    let sum = doubled(f, x);
    let (bits, back) = (local(f), build::fresh(f, Class::Float));
    set(f, bits, reg(sum));
    let top = match s {
        Size::S32 => 1 << 31,
        Size::S64 => 1 << 63,
    };
    let line = Inst::Bin {
        op,
        s,
        dst: bits,
        lhs: reg(bits),
        rhs: imm(top),
    };
    build::push(f, line);
    set(f, back, reg(bits));
    let result = doubled(f, back);
    store(f, Width::W64, at(PLACE, 8), reg(result));
    done(f, entry);
}

/// Clears the sign of each sum of a list, by a mask that a loop holds in a register.
pub fn magnitudes(f: &mut Func) {
    let entry = open(f, 2);
    let (body, exit) = (build::label(f), build::label(f));
    let (bits, back) = (local(f), build::fresh(f, Class::Float));
    jump(f, entry, body);
    build::start(f, body);
    let x = loaded(f, 0);
    let sum = doubled(f, x);
    set(f, bits, reg(sum));
    bin(f, BinOp::And, bits, reg(bits), imm(u64::MAX >> 1));
    set(f, back, reg(bits));
    let result = doubled(f, back);
    store(f, Width::W64, at(PLACE, 0), reg(result));
    bin(f, BinOp::Add, PLACE, reg(PLACE), imm(8));
    branch(f, body, words(Cond::Ult, PLACE, reg(END)), body, exit);
    build::start(f, exit);
    done(f, exit);
}

/// The bits of a loaded word, which is also added as a float if `adds`.
pub fn bits_of_loaded(f: &mut Func, adds: bool) {
    let entry = open(f, 1);
    let (x, bits) = (loaded(f, 0), local(f));
    set(f, bits, reg(x));
    if adds {
        let sum = doubled(f, x);
        store(f, Width::W64, at(PLACE, 8), reg(sum));
    }
    give(f, entry, reg(bits));
}

/// The upper lane of a loaded word, added as a float.
pub fn lane_of_loaded(f: &mut Func) {
    let entry = open(f, 1);
    let (x, bits, lane) = (loaded(f, 0), local(f), build::fresh(f, Class::Float));
    set(f, bits, reg(x));
    bin(f, BinOp::Shr, bits, reg(bits), imm(32));
    set(f, lane, reg(bits));
    let sum = doubled(f, lane);
    store(f, Width::W64, at(PLACE, 8), reg(sum));
    done(f, entry);
}

pub fn loads_float(f: &Func) -> bool {
    for k in 0..f.ninsts {
        if let Inst::Load { dst, .. } = f.insts[k] {
            return f.classes[dst.id as usize] == Class::Float;
        }
    }
    false
}

pub fn lines_on_lanes(f: &Func) -> u32 {
    let mut count = 0;
    for k in 0..f.ninsts {
        if let Inst::Lanes { .. } = f.insts[k] {
            count += 1;
        }
    }
    count
}

pub fn bits_on_lanes(r: &mut Run) {
    let before = r.lanes;
    for op in [BinOp::And, BinOp::Or, BinOp::Xor] {
        signed(&mut r.f, op, Size::S64);
        assert!(lines_on_lanes(r.simplified(false)) == 0);
        lanes::add(&mut r.lanes, LaneOp::Each { op }, Width::W64);
        signed(&mut r.f, op, Size::S64);
        assert!(lines_on_lanes(r.simplified(false)) == 1);
    }
    magnitudes(&mut r.f);
    assert!(lines_on_lanes(r.simplified(false)) == 1);
    signed(&mut r.f, BinOp::And, Size::S32);
    assert!(lines_on_lanes(r.simplified(false)) == 1);
    signed(&mut r.f, BinOp::Or, Size::S32);
    assert!(lines_on_lanes(r.simplified(false)) == 0);
    r.lanes = before;
}

/// A word that only leaves its vector register is loaded where it goes.
pub fn general_loads(r: &mut Run) {
    bits_of_loaded(&mut r.f, false);
    assert!(!loads_float(r.simplified(false)));
    bits_of_loaded(&mut r.f, true);
    assert!(loads_float(r.simplified(false)));
    lane_of_loaded(&mut r.f);
    assert!(loads_float(r.simplified(false)));
}
