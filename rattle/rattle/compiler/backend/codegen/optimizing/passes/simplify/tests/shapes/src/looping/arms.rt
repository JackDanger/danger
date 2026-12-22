// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lines that a loop does not change, in an arm of the loop.

use crate::Run;
use crate::lines::{at, bin, branch, branches, done, jump, load, local, open, set, store, words};
use ids::{Class, FnId, Label};
use machine::{Float, Size, Width};
use mid::{BinOp, Cond, FloatOp, Func, Inst, LaneOp, Operand, Reg, UnOp};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};

const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

pub const FIRST: u64 = 0x1234_5678_9abc_def1;

const SECOND: u64 = 0x7edc_ba98_7654_3211;

pub const THIRD: u64 = 0x0f1e_2d3c_4b5a_6979;

fn product(f: &mut Func, lhs: Reg, rhs: Reg) -> Reg {
    let dst = build::fresh(f, Class::Float);
    let line = Inst::FloatBin {
        op: FloatOp::Mul,
        f: Float::F64,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
    dst
}

/// Stores three numbers, and a float times three numbers and a kept square.
fn work(f: &mut Func, kept: Reg) {
    let mut all = build::fresh(f, Class::Float);
    load(f, Width::W64, all, at(PLACE, 8));
    for (k, number) in [(1, FIRST), (3, SECOND), (5, THIRD)] {
        store(f, Width::W64, at(PLACE, 16 * k), imm(number));
        let factor = build::fresh(f, Class::Float);
        set(f, factor, imm(number + 1));
        all = product(f, all, factor);
    }
    let square = product(f, kept, kept);
    all = product(f, all, square);
    store(f, Width::W64, at(PLACE, 32), reg(all));
}

/// A loop that asks for the bytes at a loaded word, or at a `fixed` place, where that word is not
/// 0.
fn guarded_prefetch(f: &mut Func, fixed: bool) {
    let entry = open(f, 2);
    let (body, asks) = (build::label(f), build::label(f));
    let (latch, exit) = (build::label(f), build::label(f));
    jump(f, entry, body);
    build::start(f, body);
    let (word, dst) = (local(f), local(f));
    load(f, Width::W32, word, at(PLACE, 0));
    branch(f, body, words(Cond::Ne, word, imm(0)), asks, latch);
    build::start(f, asks);
    let (op, s) = (UnOp::Prefetch, Size::S64);
    let src = if fixed { END } else { word };
    build::push(f, Inst::Un { op, s, dst, src });
    jump(f, asks, latch);
    build::start(f, latch);
    bin(f, BinOp::Add, PLACE, reg(PLACE), imm(4));
    branch(f, latch, words(Cond::Ult, PLACE, reg(END)), body, exit);
    build::start(f, exit);
    done(f, exit);
}

/// The test stays, also in a loop that `vector` might take.
pub fn guarded_prefetches(r: &mut Run) {
    lanes::add(&mut r.lanes, LaneOp::Each { op: BinOp::Or }, Width::W8);
    for (fixed, vectorizes) in [(false, false), (false, true), (true, false)] {
        guarded_prefetch(&mut r.f, fixed);
        assert!(branches(r.run(false, vectorizes)) == 2);
    }
    r.lanes = lanes::NONE;
}

/// Blocks that each go on where a word that they load is 0, which no step joins. Returns the last.
fn chain(f: &mut Func, first: Label, exit: Label, blocks: i32) -> Label {
    let mut last = first;
    for k in 0..blocks {
        let (word, next) = (local(f), build::label(f));
        load(f, Width::W64, word, at(PLACE, 48 + 8 * k));
        branch(f, last, words(Cond::Eq, word, imm(0)), next, exit);
        build::start(f, next);
        last = next;
    }
    last
}

/// A loop that calls, and does the work where a loaded word is not 0. It ends in a chain of
/// `padding` blocks.
pub fn turns(f: &mut Func, padding: i32) {
    let entry = open(f, 2);
    let (n, word, kept) = (local(f), local(f), build::fresh(f, Class::Float));
    let (head, arm) = (build::label(f), build::label(f));
    let (latch, exit) = (build::label(f), build::label(f));
    set(f, n, imm(0));
    load(f, Width::W64, kept, at(PLACE, 40));
    jump(f, entry, head);
    build::start(f, head);
    load(f, Width::W64, word, at(PLACE, 0));
    branch(f, head, words(Cond::Ne, word, imm(0)), arm, latch);
    build::start(f, arm);
    work(f, kept);
    jump(f, arm, latch);
    build::start(f, latch);
    let call = Inst::Call {
        callee: FnId { id: 1 },
        args: support::run::EMPTY,
        results: support::run::EMPTY,
    };
    build::push(f, call);
    bin(f, BinOp::Add, n, reg(n), imm(1));
    let last = chain(f, latch, exit, padding);
    branch(f, last, words(Cond::Ult, n, reg(END)), head, exit);
    build::start(f, exit);
    done(f, exit);
}

/// Of the blocks that store: whether one moves the number, and how many products of floats they
/// hold.
pub fn in_place(f: &Func, number: u64) -> (bool, u32) {
    let mut found = (false, 0);
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        let (mut moves, mut products, mut stores) = (false, 0, false);
        for row in insts.first..insts.first + insts.len {
            match f.insts[row as usize] {
                Inst::Move {
                    src: Operand::Imm { bits },
                    ..
                } => moves |= bits == number,
                Inst::FloatBin { .. } => products += 1,
                Inst::Store { .. } => stores = true,
                _ => {}
            }
        }
        if stores {
            found = (found.0 || moves, found.1 + products);
        }
    }
    found
}
