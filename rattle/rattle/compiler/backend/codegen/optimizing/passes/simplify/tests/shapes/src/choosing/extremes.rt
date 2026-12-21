// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The greater of a double and a number, as `max` writes it: the number where it is above the
//! double or the double is a NaN.

use crate::Run;
use crate::floats::PLACE;
use crate::lines::{at, bin, branch, branches, done, jump, load, local, open, set, store, words};
use ids::Class;
use machine::{Float, Width};
use mid::{BinOp, Cond, FloatCond, Func, Inst, LaneOp, Reg, Test};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};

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

/// Takes the greater with each number in turn.
fn raises(f: &mut Func, numbers: &[u64]) {
    let mut from = open(f, 1);
    let (x, number) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    load(f, Width::W64, x, at(PLACE, 0));
    for &bits in numbers {
        let (taken, join) = (build::label(f), build::label(f));
        set(f, number, imm(bits));
        let (is_below, is_nan) = (
            flag(f, FloatCond::Lt, x, number),
            flag(f, FloatCond::Ne, x, x),
        );
        bin(f, BinOp::Or, is_below, reg(is_below), reg(is_nan));
        branch(f, from, words(Cond::Ne, is_below, imm(0)), taken, join);
        build::start(f, taken);
        set(f, x, reg(number));
        jump(f, taken, join);
        build::start(f, join);
        from = join;
    }
    store(f, Width::W64, at(PLACE, 0), reg(x));
    done(f, from);
}

/// How many lines choose between two floats, and how many lines on lanes there are.
fn choices(f: &Func) -> (u32, u32) {
    let mut counts = (0, 0);
    for k in 0..f.ninsts {
        if let Inst::Lanes { op, .. } = f.insts[k] {
            counts.1 += 1;
            if let LaneOp::FloatChoose { .. } = op {
                counts.0 += 1;
            }
        }
    }
    counts
}

const ONE: u64 = 0x3ff0_0000_0000_0000;

const TWO: u64 = 0x4000_0000_0000_0000;

const NAN: u64 = 0x7ff8_0000_0000_0000;

/// The machine's choice would change the sign of a zero, so 0 takes a test and a mask. A NaN is
/// above nothing, so beside it both tests stay.
pub fn cases(r: &mut Run) {
    let before = r.lanes;
    for greater in [false, true] {
        lanes::add(&mut r.lanes, LaneOp::FloatChoose { greater }, Width::W64);
    }
    for cond in [FloatCond::Lt, FloatCond::Le, FloatCond::Ne] {
        lanes::add(&mut r.lanes, LaneOp::FloatTest { cond }, Width::W64);
    }
    raises(&mut r.f, &[ONE]);
    assert!(choices(r.simplified(false)) == (1, 1));
    raises(&mut r.f, &[ONE, TWO]);
    let f = r.simplified(false);
    assert!(choices(f) == (2, 2) && branches(f) == 0);
    raises(&mut r.f, &[0]);
    assert!(choices(r.simplified(false)) == (0, 2));
    raises(&mut r.f, &[NAN]);
    assert!(choices(r.simplified(false)).0 == 0);
    r.lanes = before;
}
