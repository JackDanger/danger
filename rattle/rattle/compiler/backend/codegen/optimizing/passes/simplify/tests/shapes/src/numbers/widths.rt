// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests of 8 and 16 bits, and the lines that widen them.

use crate::Run;
use crate::lines::{at, bin, branch, give, jump, load, local, open, set, store, stores, words};
use crate::looping::scans;
use ids::Class;
use machine::{Scale, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, LaneOp, Operand, Reg, Test, VectorOp};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};

const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

/// A loop that lowers each byte by 40, or to 0, and stores the greater of that and another byte.
pub fn greater_bytes(f: &mut Func) {
    let entry = open(f, 3);
    let (i, x, y, less, most) = (local(f), local(f), local(f), local(f), local(f));
    let (head, lower, none, join, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    let w = Width::W8;
    set(f, i, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    load(f, w, x, nth(PLACE, i));
    load(f, w, y, nth(Reg { id: 2 }, i));
    let (cond, lhs, rhs) = (Cond::Uge, reg(x), imm(40));
    branch(f, head, Test::Int { cond, w, lhs, rhs }, lower, none);
    build::start(f, lower);
    bin(f, BinOp::Sub, less, reg(x), imm(40));
    build::push(
        f,
        Inst::AssumeFits {
            w,
            dst: x,
            src: less,
        },
    );
    jump(f, lower, join);
    build::start(f, none);
    set(f, x, imm(0));
    jump(f, none, join);
    build::start(f, join);
    let (cond, lhs, rhs) = (Cond::Ult, reg(x), reg(y));
    let test = Test::Int { cond, w, lhs, rhs };
    let (dst, yes, no) = (most, rhs, lhs);
    build::push(f, Inst::Select { test, dst, yes, no });
    store(f, w, nth(PLACE, i), reg(most));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    branch(f, join, words(Cond::Ult, i, reg(END)), head, exit);
    build::start(f, exit);
    give(f, exit, reg(i));
}

fn nth(base: Reg, reg: Reg) -> Addr {
    let scale = Scale::X1;
    Addr {
        base: Base::Reg { reg: base },
        index: Index::Scaled { reg, scale },
        disp: 0,
    }
}

/// How many lines work on lanes of that width.
pub fn lanes_of(f: &Func, width: Width) -> u32 {
    let mut count = 0;
    for row in 0..f.ninsts {
        if let Inst::Lanes { w, .. } = f.insts[row] {
            count += (w == width) as u32;
        }
    }
    count
}

fn line(f: &mut Func, op: LaneOp, w: Width, lhs: Operand, rhs: Operand) -> Operand {
    let dst = build::fresh(f, Class::Float);
    let row = Inst::Lanes {
        op,
        w,
        dst,
        lhs,
        rhs,
    };
    build::push(f, row);
    reg(dst)
}

fn vector(f: &mut Func, op: VectorOp, w: Width, lhs: Operand, rhs: Operand) -> Operand {
    line(f, LaneOp::Vector { op }, w, lhs, rhs)
}

fn word_at(f: &mut Func, disp: i32) -> Operand {
    let a = build::fresh(f, Class::Float);
    load(f, Width::W64, a, at(PLACE, disp));
    reg(a)
}

/// What cuts a word's lanes of 32 bits before they are packed.
#[derive(Clone, Copy)]
enum Cut {
    Mask { most: u64 },
    Shift { count: u64 },
}

fn cut(f: &mut Func, how: Cut) -> Operand {
    let a = word_at(f, 0);
    match how {
        Cut::Mask { most } => {
            let op = LaneOp::Each { op: BinOp::And };
            line(f, op, Width::W32, a, imm(most * lanes::units(Width::W32)))
        }
        Cut::Shift { count } => vector(f, VectorOp::Shr, Width::W32, a, imm(count)),
    }
}

/// Lanes of 32 bits packed to 16 bits and widened again.
fn through_halves(f: &mut Func, how: Cut) {
    let entry = open(f, 2);
    let small = cut(f, how);
    let packed = vector(f, VectorOp::PackSigned, Width::W16, small, small);
    let wide = vector(f, VectorOp::ZipLow, Width::W16, packed, imm(0));
    store(f, Width::W64, at(PLACE, 8), wide);
    give(f, entry, imm(1));
}

/// Lanes of 32 bits narrowed to 16 bits and widened again.
fn through_narrowing(f: &mut Func, how: Cut) {
    let entry = open(f, 2);
    let small = cut(f, how);
    let narrowed = vector(f, VectorOp::Narrow, Width::W16, small, small);
    let wide = vector(f, VectorOp::ZipLow, Width::W16, narrowed, imm(0));
    store(f, Width::W64, at(PLACE, 8), wide);
    give(f, entry, imm(1));
}

/// Lanes of 32 bits packed beside a word of any lanes, and the upper half widened again. With
/// `first` the small lanes are the pack's first word, and the upper half is the other's.
fn through_upper_half(f: &mut Func, how: Cut, first: bool) {
    let entry = open(f, 2);
    let (small, other) = (cut(f, how), word_at(f, 16));
    let (lhs, rhs) = if first {
        (small, other)
    } else {
        (other, small)
    };
    let packed = vector(f, VectorOp::Pack, Width::W16, lhs, rhs);
    let wide = vector(f, VectorOp::ZipHigh, Width::W16, packed, imm(0));
    store(f, Width::W64, at(PLACE, 8), wide);
    give(f, entry, imm(1));
}

/// Lanes of 32 bits packed to bytes and widened again. The first zip takes a word beside the bytes.
fn through_bytes(f: &mut Func, how: Cut, other: bool) {
    let entry = open(f, 2);
    let small = cut(f, how);
    let beside = if other { word_at(f, 16) } else { imm(0) };
    let halves = vector(f, VectorOp::PackSigned, Width::W16, small, small);
    let bytes = vector(f, VectorOp::Pack, Width::W8, halves, halves);
    let zipped = vector(f, VectorOp::ZipLow, Width::W8, bytes, beside);
    let wide = vector(f, VectorOp::ZipLow, Width::W16, zipped, imm(0));
    store(f, Width::W64, at(PLACE, 8), wide);
    give(f, entry, imm(1));
}

/// How many lines pack or zip.
fn packs_and_zips(f: &Func) -> u32 {
    let mut count = 0;
    let insts = f.blocks[0].insts;
    for row in insts.first..insts.first + insts.len {
        if let Inst::Lanes {
            op:
                LaneOp::Vector {
                    op:
                        VectorOp::Pack
                        | VectorOp::PackSigned
                        | VectorOp::Narrow
                        | VectorOp::ZipLow
                        | VectorOp::ZipHigh,
                },
            ..
        } = f.insts[row as usize]
        {
            count += 1;
        }
    }
    count
}

/// A loop that stores `bytes` bytes of a word one by one, each above the last, or with `other`
/// bytes that it loads apart.
fn stores_parts(f: &mut Func, other: bool, bytes: i32) {
    let entry = open(f, 2);
    let (n, place, out, word, part) = (local(f), local(f), local(f), local(f), local(f));
    let (head, body, after) = (build::label(f), build::label(f), build::label(f));
    set(f, n, imm(0));
    jump(f, entry, head);
    build::start(f, head);
    let test = words(Cond::Ult, n, reg(Reg { id: 1 }));
    branch(f, head, test, body, after);
    build::start(f, body);
    bin(f, BinOp::Shl, place, reg(n), imm(2));
    bin(f, BinOp::Add, place, reg(place), reg(PLACE));
    bin(f, BinOp::Mul, out, reg(n), imm(bytes as u64));
    bin(f, BinOp::Add, out, reg(out), reg(PLACE));
    load(f, Width::W32, word, at(place, 0));
    bin(f, BinOp::Xor, word, reg(word), imm(1));
    for k in 0..bytes {
        if other {
            load(f, Width::W8, part, at(place, 1024 * (k + 1)));
        } else {
            bin(f, BinOp::Shr, part, reg(word), imm(8 * k as u64));
        }
        store(f, Width::W8, at(out, 8192 + k), reg(part));
    }
    bin(f, BinOp::Add, n, reg(n), imm(1));
    jump(f, body, head);
    build::start(f, after);
    give(f, after, imm(1));
}

/// How many lines pack lanes.
fn packs(f: &Func) -> u32 {
    let mut count = 0;
    for row in 0..f.ninsts {
        if let Inst::Lanes {
            op:
                LaneOp::Vector {
                    op: VectorOp::Pack | VectorOp::PackSigned | VectorOp::Narrow,
                },
            ..
        } = f.insts[row]
        {
            count += 1;
        }
    }
    count
}

/// The bytes of a word, stored one by one in a loop, go as a word before the loop gets lanes. Other
/// bytes stay as they are, and so do three in a row, which would merge only in part.
pub fn joined_bytes(r: &mut Run) {
    let before = r.lanes;
    r.lanes.widths = [u64::MAX; 8];
    stores_parts(&mut r.f, false, 4);
    let f = r.run(false, true);
    assert!(scans::lane_lines(f) > 0 && packs(f) == 0 && stores(f, Width::W8) == 0);
    stores_parts(&mut r.f, true, 4);
    let f = r.run(false, true);
    assert!(stores(f, Width::W8) >= 4 && stores(f, Width::W32) == 0);
    stores_parts(&mut r.f, false, 3);
    assert!(scans::lane_lines(r.run(false, true)) > 0);
    r.lanes = before;
}

/// A zip with 0 undoes a pack of lanes that the pack leaves as they are, and of no others.
pub fn unpacks(r: &mut Run) {
    for how in [Cut::Mask { most: 0xff }, Cut::Shift { count: 24 }] {
        through_bytes(&mut r.f, how, false);
        assert!(packs_and_zips(r.simplified(false)) == 0);
    }
    through_bytes(&mut r.f, Cut::Mask { most: 0x1ff }, false);
    assert!(packs_and_zips(r.simplified(false)) > 0);
    through_bytes(&mut r.f, Cut::Mask { most: 0xff }, true);
    assert!(packs_and_zips(r.simplified(false)) > 0);
    for how in [Cut::Mask { most: 0xffff }, Cut::Shift { count: 16 }] {
        through_halves(&mut r.f, how);
        assert!(packs_and_zips(r.simplified(false)) > 0);
        through_narrowing(&mut r.f, how);
        assert!(packs_and_zips(r.simplified(false)) == 0);
    }
    through_narrowing(&mut r.f, Cut::Mask { most: 0x1ffff });
    assert!(packs_and_zips(r.simplified(false)) > 0);
    let small = Cut::Mask { most: 0xff };
    through_upper_half(&mut r.f, small, false);
    assert!(packs_and_zips(r.simplified(false)) == 0);
    through_upper_half(&mut r.f, small, true);
    assert!(packs_and_zips(r.simplified(false)) > 0);
}
