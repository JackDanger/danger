// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cells of a loop held in registers. A loop with a cell gets a copy before it, so that the
//! function has two loops. The file also has a local array that a loop within a loop updates in
//! place.

use crate::lines::{
    at, bin, branch, done, jump, load, local, loop_loads, loops, open, set, store, stores, words,
};
use crate::{Run, zeroed};
use ids::Class;
use machine::{Float, Scale, Width};
use mid::{Addr, Base, BinOp, BlockOp, Both, Cond, FloatOp, Func, Index, Inst, LaneOp, Reg};
use mid_flow::dom::Dom;
use mid_flow::graph::Graph;
use mid_flow::loops::Loops;
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use refusal::{Outcome, Refusal};
use simplify::outcome_after;

const CELL: Reg = Reg { id: 0 };

const FROM: Reg = Reg { id: 1 };

const END: Reg = Reg { id: 2 };

/// `*cell` gains `count` words in each turn and is stored back with width `last`, and `a[i]` takes
/// the whole word. A store of 4 bytes lies inside the cell and makes it no cell.
pub fn sums(f: &mut Func, count: i32, last: Width) {
    let entry = open(f, 3);
    let (turn, at_now, sum, word) = (local(f), local(f), local(f), local(f));
    let (round, after) = (build::label(f), build::label(f));
    set(f, turn, imm(0));
    set(f, at_now, reg(FROM));
    jump(f, entry, round);
    build::start(f, round);
    load(f, Width::W64, sum, at(CELL, 0));
    for k in 0..count {
        load(f, Width::W64, word, at(at_now, 8 * k));
        bin(f, BinOp::Xor, sum, reg(sum), reg(word));
        bin(f, BinOp::Add, sum, reg(sum), imm(k as u64));
    }
    store(f, last, at(CELL, 0), reg(sum));
    store(f, Width::W64, at(at_now, 0), reg(sum));
    bin(f, BinOp::Add, at_now, reg(at_now), imm(8 * count as u64));
    bin(f, BinOp::Add, turn, reg(turn), imm(1));
    branch(f, round, words(Cond::Ult, turn, reg(END)), round, after);
    build::start(f, after);
    done(f, after);
}

fn in_area(index: Reg, disp: i32) -> Addr {
    Addr {
        base: Base::Area,
        index: Index::Scaled {
            reg: index,
            scale: Scale::X1,
        },
        disp,
    }
}

/// What follows the inner loop.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Then {
    Nothing,
    StoredByte,
    LoopOfStores,
}

/// `END` times over, `area[k + to] = area[k] ^ from[k]` for `len` bytes.
fn updates(f: &mut Func, len: u64, to: i32, then: Then) {
    let entry = open(f, 3);
    f.area = 64;
    let (turn, k, place, old, new) = (local(f), local(f), local(f), local(f), local(f));
    let (outer, inner) = (build::label(f), build::label(f));
    let (latch, after) = (build::label(f), build::label(f));
    set(f, turn, imm(0));
    jump(f, entry, outer);
    build::start(f, outer);
    set(f, k, imm(0));
    jump(f, outer, inner);
    build::start(f, inner);
    load(f, Width::W8, old, in_area(k, 0));
    bin(f, BinOp::Add, place, reg(FROM), reg(k));
    load(f, Width::W8, new, at(place, 0));
    bin(f, BinOp::Xor, new, reg(new), reg(old));
    store(f, Width::W8, in_area(k, to), reg(new));
    bin(f, BinOp::Add, k, reg(k), imm(1));
    let (between, stores) = (build::label(f), build::label(f));
    branch(f, inner, words(Cond::Ult, k, imm(len)), inner, between);
    build::start(f, between);
    match then {
        Then::Nothing => jump(f, between, latch),
        Then::StoredByte => {
            store(f, Width::W8, at(CELL, 0), reg(turn));
            jump(f, between, latch);
        }
        Then::LoopOfStores => jump(f, between, stores),
    }
    build::start(f, stores);
    load(f, Width::W8, old, at(CELL, 1));
    store(f, Width::W8, at(CELL, 0), reg(old));
    bin(f, BinOp::Add, k, reg(k), reg(old));
    branch(f, stores, words(Cond::Ult, k, reg(END)), stores, latch);
    build::start(f, latch);
    bin(f, BinOp::Add, turn, reg(turn), imm(1));
    branch(f, latch, words(Cond::Ult, turn, reg(END)), outer, after);
    build::start(f, after);
    load(f, Width::W64, old, in_area(END, 0));
    store(f, Width::W32, at(CELL, 0), reg(old));
    done(f, after);
}

/// Such a loop goes to lanes before it is unrolled, if it has 16 turns, stores where it loaded or
/// fills whole registers, and no byte is stored beside it. Two whole registers go in any case. One
/// that is unrolled keeps its stores of bytes, though a copy of it may share words.
fn updated_arrays(r: &mut Run) {
    lanes::add(&mut r.lanes, LaneOp::Each { op: BinOp::Xor }, Width::W8);
    for (len, to, then, in_lanes) in [
        (16, 0, Then::Nothing, true),
        (8, 0, Then::Nothing, false),
        (16, 32, Then::Nothing, true),
        (16, 0, Then::StoredByte, false),
        (16, 0, Then::LoopOfStores, false),
        (24, 0, Then::Nothing, true),
        (24, 32, Then::Nothing, false),
        (24, 0, Then::StoredByte, false),
        (32, 32, Then::StoredByte, true),
    ] {
        updates(&mut r.f, len, to, then);
        let f = r.run(true, true);
        assert!((stores(f, Width::W8) < 8 && stores(f, Width::W64) > 0) == in_lanes);
    }
    r.lanes = lanes::NONE;
}

/// How big the function is.
fn size_of(f: &Func) -> (usize, usize, usize) {
    (f.nblocks, f.ninsts, f.nregs)
}

/// A cell gets a copy of its loop, over a turn of more rows and a longer stride than a wide loop
/// takes too. A store inside the cell leaves the loop alone, and the function as it was with no
/// look for cells.
pub fn held_cells(r: &mut Run) {
    sums(&mut r.f, 1, Width::W64);
    assert!(loops(r.run(false, true)) == 2);
    sums(&mut r.f, 32, Width::W64);
    assert!(loops(r.run(false, true)) == 2);
    sums(&mut r.f, 1, Width::W32);
    let plain = size_of(r.run(false, false));
    sums(&mut r.f, 1, Width::W32);
    assert!(size_of(r.run(false, true)) == plain);
    assert!(loops(&r.f) == 1);
    went_back(r);
    updated_arrays(r);
    stored_floats(r);
    fused_lines(r);
}

/// Each of `count` words, from 8 bytes past `CELL` on, gains the word that the turn reads, as a
/// float or on lanes.
fn float_sums(f: &mut Func, count: i32, on_lanes: bool) {
    let entry = open(f, 3);
    let (turn, word) = (local(f), build::fresh(f, Class::Float));
    let (round, after) = (build::label(f), build::label(f));
    set(f, turn, imm(0));
    jump(f, entry, round);
    build::start(f, round);
    load(f, Width::W64, word, at(FROM, 0));
    for k in 1..count + 1 {
        let sum = build::fresh(f, Class::Float);
        load(f, Width::W64, sum, at(CELL, 8 * k));
        let line = if on_lanes {
            Inst::Lanes {
                op: LaneOp::Each { op: BinOp::Add },
                w: Width::W32,
                dst: sum,
                lhs: reg(sum),
                rhs: reg(word),
            }
        } else {
            Inst::FloatBin {
                op: FloatOp::Add,
                f: Float::F64,
                dst: sum,
                lhs: sum,
                rhs: word,
            }
        };
        build::push(f, line);
        store(f, Width::W64, at(CELL, 8 * k), reg(sum));
    }
    bin(f, BinOp::Add, FROM, reg(FROM), imm(8));
    bin(f, BinOp::Add, turn, reg(turn), imm(1));
    branch(f, round, words(Cond::Ult, turn, reg(END)), round, after);
    build::start(f, after);
    done(f, after);
}

/// Cells that are stored take three quarters of the vector registers, where a float past the
/// budget for any cell counts four words. The copy of the loop still loads those that follow.
fn stored_floats(r: &mut Run) {
    let (mut g, mut d, mut l) = (zeroed::<Graph>(), zeroed::<Dom>(), zeroed::<Loops>());
    lanes::add(&mut r.lanes, LaneOp::Each { op: BinOp::Add }, Width::W32);
    for (on_lanes, most) in [(true, 48), (false, 36)] {
        float_sums(&mut r.f, 97, on_lanes);
        let f = r.run(false, true);
        assert!(loop_loads(f, &mut g, &mut d, &mut l, 8 * most) == 1);
        assert!(loop_loads(f, &mut g, &mut d, &mut l, 8 * most + 8) == 2);
    }
    r.lanes = lanes::NONE;
}

fn both(f: &mut Func, base: Reg) -> Both {
    let (low, high) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    load(f, Width::W64, low, at(base, 0));
    load(f, Width::W64, high, at(base, 8));
    Both { low, high }
}

/// Two words at `CELL` take in two other words in each turn, which then take the results.
fn fused_cells(f: &mut Func) {
    let entry = open(f, 3);
    let (i, place) = (local(f), local(f));
    let (round, after) = (build::label(f), build::label(f));
    set(f, i, imm(0));
    set(f, place, reg(FROM));
    jump(f, entry, round);
    build::start(f, round);
    let (a, c) = (both(f, place), both(f, CELL));
    for (high, disp) in [(false, 0), (true, 8)] {
        let dst = build::fresh(f, Class::Float);
        let line = Inst::Block {
            op: BlockOp::FusedDoubles,
            high,
            dst,
            a,
            b: a,
            c,
        };
        build::push(f, line);
        store(f, Width::W64, at(CELL, disp), reg(dst));
        store(f, Width::W64, at(place, disp), reg(dst));
    }
    bin(f, BinOp::Add, place, reg(place), imm(16));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    branch(f, round, words(Cond::Ult, i, reg(END)), round, after);
    build::start(f, after);
    done(f, after);
}

/// Two words at `CELL`, which no turn writes, are the addend or a factor of each turn's product.
fn fused_numbers(f: &mut Func, adds: bool) {
    let entry = open(f, 3);
    let (i, place) = (local(f), local(f));
    let (round, after) = (build::label(f), build::label(f));
    set(f, i, imm(0));
    set(f, place, reg(FROM));
    jump(f, entry, round);
    build::start(f, round);
    let (a, kept) = (both(f, place), both(f, CELL));
    let (b, c) = if adds { (a, kept) } else { (kept, a) };
    for (high, disp) in [(false, 0), (true, 8)] {
        let dst = build::fresh(f, Class::Float);
        let line = Inst::Block {
            op: BlockOp::FusedDoubles,
            high,
            dst,
            a,
            b,
            c,
        };
        build::push(f, line);
        store(f, Width::W64, at(place, disp), reg(dst));
    }
    bin(f, BinOp::Add, place, reg(place), imm(16));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    branch(f, round, words(Cond::Ult, i, reg(END)), round, after);
    build::start(f, after);
    done(f, after);
}

/// A fused product is a row of a turn. An addend is held, and so is a factor.
fn fused_lines(r: &mut Run) {
    r.lanes.widths = [u64::MAX; 8];
    fused_cells(&mut r.f);
    assert!(loops(r.run(false, true)) == 2);
    for adds in [true, false] {
        fused_numbers(&mut r.f, adds);
        assert!(loops(r.run(false, true)) == 2);
    }
    r.lanes = lanes::NONE;
}

/// What was kept comes back in place of another function, with what unrolling had spent by then,
/// and a check's refusal stays.
fn went_back(r: &mut Run) {
    sums(&mut r.f, 1, Width::W64);
    let kept = size_of(&r.f);
    r.s.unroll.grown = 3;
    r.s.unroll.widened = false;
    r.back.save(&r.f, &r.s);
    r.s.unroll.grown = 300;
    r.s.unroll.widened = true;
    sums(&mut r.f, 32, Width::W64);
    assert!(size_of(&r.f) != kept);
    r.back.go_back(&mut r.f, &mut r.s, Outcome::Ok);
    assert!(size_of(&r.f) == kept);
    assert!(r.s.unroll.grown == 3 && !r.s.unroll.widened);
    let too_large = Outcome::Refused {
        why: Refusal::TooLarge,
        detail: 0,
    };
    let refused = Outcome::Refused {
        why: Refusal::SearchRefused,
        detail: 0,
    };
    assert!(matches!(outcome_after(too_large, Outcome::Ok), Outcome::Ok));
    assert!(!matches!(outcome_after(refused, Outcome::Ok), Outcome::Ok));
}
