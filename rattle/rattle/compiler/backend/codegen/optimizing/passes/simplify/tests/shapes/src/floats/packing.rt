// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two floats of 32 bits that code joins in a word by way of general registers. Like operations
//! give one line on the word, loads that lie side by side give one load, and the rest gives a pick.

use crate::Run;
use crate::floats::by_hand::{float_lines, lane_sum, on_singles, single};
use crate::floats::{PLACE, loaded};
use crate::lines::{at, bin, branch, done, jump, load, local, open, set, store, words};
use ids::Class;
use machine::Width;
use mid::{BinOp, Cond, FloatOp, Func, Inst, LaneOp, Reg, VectorOp};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};

/// The word of the two floats goes to memory by a vector register.
fn store_word(f: &mut Func, low: Reg, high: Reg) {
    let (bits, above) = (local(f), local(f));
    let (up, word) = (local(f), local(f));
    let dst = build::fresh(f, Class::Float);
    set(f, bits, reg(low));
    set(f, above, reg(high));
    bin(f, BinOp::Shl, up, reg(above), imm(32));
    bin(f, BinOp::Or, word, reg(bits), reg(up));
    set(f, dst, reg(word));
    store(f, Width::W64, at(PLACE, 32), reg(dst));
}

fn line(f: &mut Func, op: VectorOp, w: Width, word: Reg, count: u64) -> Reg {
    let dst = build::fresh(f, Class::Float);
    let op = LaneOp::Vector { op };
    let (lhs, rhs) = (reg(word), imm(count));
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

/// Two sums of a lane of a word and the square of a float. Each float is loaded beside the other.
/// A store into the first of them, if asked for, comes after the sums.
fn sums_of_squares(f: &mut Func, stores: bool) {
    let entry = open(f, 1);
    let acc = loaded(f, 0);
    let low = line(f, VectorOp::ZipLow, Width::W32, acc, 0);
    let high = line(f, VectorOp::Shr, Width::W64, acc, 32);
    let (x, y) = (single(f, 8), single(f, 12));
    let (xx, yy) = (
        on_singles(f, FloatOp::Mul, x, x),
        on_singles(f, FloatOp::Mul, y, y),
    );
    let (first, second) = (
        on_singles(f, FloatOp::Add, low, xx),
        on_singles(f, FloatOp::Add, high, yy),
    );
    if stores {
        store(f, Width::W32, at(PLACE, 8), imm(0));
    }
    store_word(f, first, second);
    done(f, entry);
}

/// A sum and a product, of floats that lie side by side.
fn unlike(f: &mut Func) {
    let entry = open(f, 1);
    let (a, b) = (single(f, 0), single(f, 4));
    let (c, d) = (single(f, 8), single(f, 12));
    let (sum, product) = (
        on_singles(f, FloatOp::Add, a, c),
        on_singles(f, FloatOp::Mul, b, d),
    );
    store_word(f, sum, product);
    done(f, entry);
}

/// Two sums of one float and each of two that lie side by side.
fn one_shared(f: &mut Func) {
    let entry = open(f, 1);
    let shared = single(f, 16);
    let (x, y) = (single(f, 8), single(f, 12));
    let (first, second) = (
        on_singles(f, FloatOp::Add, shared, x),
        on_singles(f, FloatOp::Add, shared, y),
    );
    store_word(f, first, second);
    done(f, entry);
}

fn loads(f: &Func, width: Width) -> u32 {
    let mut count = 0;
    for k in 0..f.ninsts {
        if let Inst::Load { w, .. } = f.insts[k] {
            if w == width {
                count += 1;
            }
        }
    }
    count
}

fn picks(f: &Func, low: u8, high: u8) -> u32 {
    let mut count = 0;
    for k in 0..f.ninsts {
        if let Inst::Lanes {
            op: LaneOp::Pick { low: a, high: b },
            ..
        } = f.insts[k]
        {
            if a == low && b == high {
                count += 1;
            }
        }
    }
    count
}

/// A loop that joins the sums of two words in a word by way of general registers, in each turn. A
/// general register takes it back after the loop.
fn joined_in_loop(f: &mut Func) {
    let entry = open(f, 2);
    let at_now = local(f);
    let (round, after) = (build::label(f), build::label(f));
    set(f, at_now, reg(PLACE));
    jump(f, entry, round);
    build::start(f, round);
    let mut word = [PLACE; 2];
    for k in 0..2 {
        word[k] = build::fresh(f, Class::Float);
        load(f, Width::W64, word[k], at(at_now, 8 * k as i32));
    }
    let low = lane_sum(f, word[0], word[1], false, false);
    let high = lane_sum(f, word[0], word[1], true, false);
    let (up, joined) = (local(f), local(f));
    let dst = build::fresh(f, Class::Float);
    bin(f, BinOp::Shl, up, reg(high), imm(32));
    bin(f, BinOp::Or, joined, reg(low), reg(up));
    set(f, dst, reg(joined));
    bin(f, BinOp::Add, at_now, reg(at_now), imm(32));
    branch(
        f,
        round,
        words(Cond::Ult, at_now, reg(Reg { id: 1 })),
        round,
        after,
    );
    build::start(f, after);
    let back = local(f);
    set(f, back, reg(dst));
    store(f, Width::W64, at(PLACE, 0), reg(back));
    done(f, after);
}

/// The caller's set of lines has the sum, the zip, the shift and both picks.
pub fn cases(r: &mut Run) {
    // A word that a general register takes back after the loop still joins in it.
    joined_in_loop(&mut r.f);
    assert!(float_lines(r.simplified(false)) == (1, 0));
    lanes::add(&mut r.lanes, LaneOp::Float { op: FloatOp::Mul }, Width::W32);
    sums_of_squares(&mut r.f, false);
    let f = r.simplified(false);
    assert!(float_lines(f) == (2, 0) && picks(f, 0, 2) == 0);
    assert!(loads(f, Width::W32) == 0);
    sums_of_squares(&mut r.f, true);
    assert!(loads(r.simplified(false), Width::W32) == 2);
    unlike(&mut r.f);
    let f = r.simplified(false);
    assert!(float_lines(f) == (0, 2) && picks(f, 0, 2) == 1);
    one_shared(&mut r.f);
    let f = r.simplified(false);
    assert!(float_lines(f) == (1, 0) && picks(f, 0, 0) == 1);
    assert!(loads(f, Width::W32) == 1);
}
