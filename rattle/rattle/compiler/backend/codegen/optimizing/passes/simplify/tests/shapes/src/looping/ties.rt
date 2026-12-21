// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Three-way orders against two bounds in a loop, as a clamp makes them.

use crate::Run;
use crate::lines::{at, bin, branch, give, jump, load, local, open, selects, set, words};
use ids::Label;
use machine::Width;
use mid::{BinOp, Cond, Func, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};

const ITEMS: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

const LOW: u64 = 1 << 62;

const HIGH: u64 = 3 << 62;

/// Ends `from` with the order of `x` and the bound, and goes to `yes` if it is `asked`. A tie goes
/// to `no`.
fn orders(f: &mut Func, from: Label, x: Reg, bound: u64, asked: u64, yes: Label, no: Label) {
    let (less, more, sided) = (build::label(f), build::label(f), build::label(f));
    let apart = build::label(f);
    let side = local(f);
    branch(f, from, words(Cond::Ult, x, imm(bound)), less, more);
    for (block, number) in [(less, 0), (more, 2)] {
        build::start(f, block);
        set(f, side, imm(number));
        jump(f, block, sided);
    }
    build::start(f, sided);
    branch(f, sided, words(Cond::Eq, x, imm(bound)), no, apart);
    build::start(f, apart);
    branch(f, apart, words(Cond::Eq, side, imm(asked)), yes, no);
}

/// Sums the items, each clamped.
fn clamps(f: &mut Func) {
    let entry = open(f, 2);
    let (place, sum, x, kept) = (local(f), local(f), local(f), local(f));
    let (head, low, upper) = (build::label(f), build::label(f), build::label(f));
    let (high, inside, body) = (build::label(f), build::label(f), build::label(f));
    let (join, out) = (build::label(f), build::label(f));
    set(f, place, reg(ITEMS));
    set(f, sum, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    branch(f, head, words(Cond::Ult, place, reg(END)), body, out);
    build::start(f, body);
    load(f, Width::W64, x, at(place, 0));
    orders(f, body, x, LOW, 0, low, upper);
    build::start(f, upper);
    orders(f, upper, x, HIGH, 2, high, inside);
    for (block, value) in [(low, imm(LOW)), (high, imm(HIGH)), (inside, reg(x))] {
        build::start(f, block);
        set(f, kept, value);
        jump(f, block, join);
    }
    build::start(f, join);
    bin(f, BinOp::Shr, x, reg(sum), imm(3));
    bin(f, BinOp::Xor, kept, reg(kept), reg(x));
    bin(f, BinOp::Add, sum, reg(sum), reg(kept));
    bin(f, BinOp::Add, place, reg(place), imm(8));
    jump(f, join, head);
    build::start(f, out);
    give(f, out, reg(sum));
}

/// The tie with the lower bound costs no select of its own.
pub fn cases(r: &mut Run) {
    clamps(&mut r.f);
    assert!(selects(r.simplified(false)) == 2);
}
