// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Vectors that a loop carries, and lines that are to stay out of pairs.

use crate::lines::{at, bin, branch, done, jump, load, local, open, set, store, words};
use ids::Class;
use machine::Width;
use mid::{BinOp, Cond, FloatOp, Func, Inst, LaneOp, Operand, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

pub const SLIDE: LaneOp = LaneOp::Slide { skip: 1 };

pub const XOR: LaneOp = LaneOp::Each { op: BinOp::Xor };

pub const PRODUCT: LaneOp = LaneOp::Float { op: FloatOp::Mul };

pub const SUM: LaneOp = LaneOp::Float { op: FloatOp::Add };

/// How the runs of `four_runs` touch each other.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Runs {
    Apart,
    /// Each product reads the product of the run before.
    Chained,
    /// Each run stores its product.
    Storing,
}

fn on_lanes(f: &mut Func, op: LaneOp, dst: Reg, lhs: Reg, rhs: Reg) {
    let line = Inst::Lanes {
        op,
        w: Width::W64,
        dst,
        lhs: reg(lhs),
        rhs: reg(rhs),
    };
    build::push(f, line);
}

/// `v = rotated(v) ^ loaded` in each turn.
pub fn folded(f: &mut Func) {
    let entry = open(f, 2);
    let mut v = [PLACE; 6];
    for k in 0..6 {
        v[k] = build::fresh(f, Class::Float);
    }
    let at_now = local(f);
    let (round, after) = (build::label(f), build::label(f));
    set(f, v[0], imm(0));
    set(f, v[1], imm(0));
    set(f, at_now, reg(PLACE));
    jump(f, entry, round);
    build::start(f, round);
    load(f, Width::W64, v[2], at(at_now, 0));
    load(f, Width::W64, v[3], at(at_now, 8));
    on_lanes(f, SLIDE, v[4], v[0], v[1]);
    on_lanes(f, SLIDE, v[5], v[1], v[0]);
    on_lanes(f, XOR, v[0], v[4], v[2]);
    on_lanes(f, XOR, v[1], v[5], v[3]);
    bin(f, BinOp::Add, at_now, reg(at_now), imm(16));
    branch(f, round, words(Cond::Ult, at_now, reg(END)), round, after);
    build::start(f, after);
    store(f, Width::W64, at(PLACE, 0), reg(v[0]));
    store(f, Width::W64, at(PLACE, 8), reg(v[1]));
    done(f, after);
}

/// Whether the first slide starts in the low half of a register.
pub fn starts_low(f: &Func) -> bool {
    for k in 0..f.ninsts {
        if let Inst::Lanes {
            op: LaneOp::Slide { .. },
            lhs: Operand::Reg { reg: first },
            ..
        } = f.insts[k]
        {
            return f.classes[first.id as usize] == Class::Low;
        }
    }
    false
}

/// `v ^= loaded` in each turn, of which there may be none, and then the `Xor` of the two words.
pub fn summed(f: &mut Func) {
    let entry = open(f, 2);
    let mut v = [PLACE; 4];
    for k in 0..4 {
        v[k] = build::fresh(f, Class::Float);
    }
    let at_now = local(f);
    let (round, after) = (build::label(f), build::label(f));
    set(f, v[0], imm(0));
    set(f, v[1], imm(0));
    set(f, at_now, reg(PLACE));
    branch(f, entry, words(Cond::Ult, at_now, reg(END)), round, after);
    build::start(f, round);
    load(f, Width::W64, v[2], at(at_now, 0));
    load(f, Width::W64, v[3], at(at_now, 8));
    on_lanes(f, XOR, v[0], v[0], v[2]);
    on_lanes(f, XOR, v[1], v[1], v[3]);
    bin(f, BinOp::Add, at_now, reg(at_now), imm(16));
    branch(f, round, words(Cond::Ult, at_now, reg(END)), round, after);
    build::start(f, after);
    on_lanes(f, XOR, v[0], v[0], v[1]);
    store(f, Width::W64, at(PLACE, 0), reg(v[0]));
    done(f, after);
}

/// `sums[k] += loaded[k] * factor` for four words in each turn, one word after the other.
pub fn four_runs(f: &mut Func, runs: Runs) {
    let entry = open(f, 2);
    let (factor, at_now) = (build::fresh(f, Class::Float), local(f));
    let mut sums = [PLACE; 4];
    for k in 0..4 {
        sums[k] = build::fresh(f, Class::Float);
        set(f, sums[k], imm(0));
    }
    let (round, after) = (build::label(f), build::label(f));
    load(f, Width::W64, factor, at(PLACE, 0));
    set(f, at_now, reg(PLACE));
    jump(f, entry, round);
    build::start(f, round);
    let mut last = factor;
    for k in 0..4 {
        let (word, product) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
        load(f, Width::W64, word, at(at_now, 8 * k as i32));
        match runs {
            Runs::Chained => on_lanes(f, PRODUCT, product, word, last),
            _ => on_lanes(f, PRODUCT, product, word, factor),
        }
        on_lanes(f, SUM, sums[k], sums[k], product);
        if let Runs::Storing = runs {
            store(f, Width::W64, at(at_now, 64 + 8 * k as i32), reg(product));
        }
        last = product;
    }
    bin(f, BinOp::Add, at_now, reg(at_now), imm(32));
    branch(f, round, words(Cond::Ult, at_now, reg(END)), round, after);
    build::start(f, after);
    for k in 0..4 {
        store(f, Width::W64, at(PLACE, 8 * k as i32), reg(sums[k]));
    }
    done(f, after);
}

/// Code written on vectors: words at 0 and 8 side by side, and then the word at 16, each with a
/// product but the first.
pub fn side_by_side(f: &mut Func) {
    let entry = open(f, 2);
    let (factor, at_now) = (build::fresh(f, Class::Float), local(f));
    let mut sums = [PLACE; 3];
    let mut loaded = [PLACE; 3];
    for k in 0..3 {
        sums[k] = build::fresh(f, Class::Float);
        loaded[k] = build::fresh(f, Class::Float);
        set(f, sums[k], imm(0));
    }
    let (second, third) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    let (round, after) = (build::label(f), build::label(f));
    load(f, Width::W64, factor, at(PLACE, 0));
    set(f, at_now, reg(PLACE));
    jump(f, entry, round);
    build::start(f, round);
    load(f, Width::W64, loaded[0], at(at_now, 0));
    load(f, Width::W64, loaded[1], at(at_now, 8));
    on_lanes(f, PRODUCT, second, loaded[1], factor);
    load(f, Width::W64, loaded[2], at(at_now, 16));
    on_lanes(f, PRODUCT, third, loaded[2], factor);
    on_lanes(f, SUM, sums[0], sums[0], loaded[0]);
    on_lanes(f, SUM, sums[1], sums[1], second);
    on_lanes(f, SUM, sums[2], sums[2], third);
    bin(f, BinOp::Add, at_now, reg(at_now), imm(24));
    branch(f, round, words(Cond::Ult, at_now, reg(END)), round, after);
    build::start(f, after);
    for k in 0..3 {
        store(f, Width::W64, at(PLACE, 8 * k as i32), reg(sums[k]));
    }
    done(f, after);
}

/// Whether the first line on floats comes before the load of the word at `disp`.
pub fn waits_for_product(f: &Func, disp: i32) -> bool {
    for k in 0..f.ninsts {
        match f.insts[k] {
            Inst::Load { addr, .. } if addr.disp == disp => return false,
            Inst::Lanes {
                op: LaneOp::Float { .. },
                ..
            } => return true,
            _ => {}
        }
    }
    false
}

/// How many loads fill two words of one register.
pub fn paired_loads(f: &Func) -> u32 {
    let mut pairs = 0;
    for k in 0..f.ninsts {
        if let Inst::Load { dst, .. } = f.insts[k] {
            pairs += (f.classes[dst.id as usize] == Class::Low) as u32;
        }
    }
    pairs
}

pub fn has_pair(f: &Func) -> bool {
    for r in 0..f.nregs {
        if f.classes[r] == Class::High {
            return true;
        }
    }
    false
}

/// Whether a row copies a high half to a register of its own.
pub fn copies_out(f: &Func) -> bool {
    for k in 0..f.ninsts {
        if let Inst::Move {
            dst,
            src: Operand::Reg { reg: from },
        } = f.insts[k]
        {
            if f.classes[from.id as usize] == Class::High
                && f.classes[dst.id as usize] == Class::Float
            {
                return true;
            }
        }
    }
    false
}
