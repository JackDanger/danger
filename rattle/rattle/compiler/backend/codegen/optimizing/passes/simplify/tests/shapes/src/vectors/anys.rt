// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether any lane passes a test, as `vector` leaves it: an `Or` of the lanes' flags, folded by
//! shifts. Short searches, chains of flags and products by a sign come after.

use crate::Run;
use crate::lines::{at, bin, branch, give, jump, load, local, loops, open, set, words};
use crate::looping::scans;
use crate::numbers::words::{first_flag_late, sum_of_flags, times_sign};
use ids::{Class, Label};
use machine::{Scale, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, LaneOp, Operand, Reg, Test, VectorOp};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use support::word;

const PLACE: Reg = Reg { id: 0 };

const OTHER: Reg = Reg { id: 1 };

const AND: LaneOp = LaneOp::Each { op: BinOp::And };

const OR: LaneOp = LaneOp::Each { op: BinOp::Or };

const XOR: LaneOp = LaneOp::Each { op: BinOp::Xor };

const AND_NOT: LaneOp = LaneOp::Vector {
    op: VectorOp::AndNot,
};

const SHR: LaneOp = LaneOp::Vector { op: VectorOp::Shr };

const TOPS: LaneOp = LaneOp::Vector { op: VectorOp::Tops };

/// How a word is made from a mask.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Word {
    /// 1 where the mask is set.
    Set,
    /// 1 where the mask is clear.
    Clear,
    /// The flags of `Set`, flipped by an `Xor`.
    Flipped,
    /// The mask itself, which has no flags.
    Mask,
    /// The `Or` of `Set` and `Clear` flags of two masks.
    Mixed,
}

fn line(f: &mut Func, op: LaneOp, w: Width, lhs: Operand, rhs: Operand) -> Reg {
    let dst = build::fresh(f, Class::Float);
    let row = Inst::Lanes {
        op,
        w,
        dst,
        lhs,
        rhs,
    };
    build::push(f, row);
    dst
}

/// The mask of the equal lanes of the two words at `disp`.
fn mask(f: &mut Func, w: Width, disp: i32) -> Reg {
    let (a, b) = (build::fresh(f, Class::Float), build::fresh(f, Class::Float));
    load(f, Width::W64, a, at(PLACE, disp));
    load(f, Width::W64, b, at(PLACE, disp + 8));
    line(f, LaneOp::Test { cond: Cond::Eq }, w, reg(a), reg(b))
}

fn made(f: &mut Func, w: Width, disp: i32, kind: Word) -> Reg {
    let m = reg(mask(f, w, disp));
    let ones = imm(lanes::units(w));
    match kind {
        Word::Set => line(f, AND, w, m, ones),
        Word::Clear => line(f, AND_NOT, w, m, ones),
        Word::Flipped => {
            let set = reg(line(f, AND, w, m, ones));
            line(f, XOR, w, set, ones)
        }
        Word::Mask => line(f, OR, w, m, m),
        Word::Mixed => {
            let set = reg(line(f, AND, w, m, ones));
            let other = reg(mask(f, w, disp + 32));
            let clear = reg(line(f, AND_NOT, w, other, ones));
            line(f, OR, w, set, clear)
        }
    }
}

/// In a general register, the word with all its lanes of `w` folded into the low one.
fn folded(f: &mut Func, w: Width, word: Reg) -> Reg {
    let mut x = word;
    let mut by = 32;
    while by >= word::bits(w) {
        let upper = line(f, SHR, Width::W64, reg(x), imm(by as u64));
        x = line(f, OR, Width::W64, reg(x), reg(upper));
        by /= 2;
    }
    let dst = local(f);
    build::push(f, Inst::Move { dst, src: reg(x) });
    dst
}

/// The fold of one word of that kind.
fn one(f: &mut Func, w: Width, kind: Word) -> Reg {
    let word = made(f, w, 0, kind);
    folded(f, w, word)
}

/// The fold of the `Or` of two words of those kinds.
fn two(f: &mut Func, w: Width, first: Word, second: Word) -> Reg {
    let (x, y) = (made(f, w, 0, first), made(f, w, 16, second));
    let word = line(f, OR, w, reg(x), reg(y));
    folded(f, w, word)
}

/// Gives the low bits of the fold.
fn give_low(f: &mut Func, from: Label, read: Width, fold: Reg) {
    let dst = local(f);
    let row = Inst::Zext {
        from: read,
        dst,
        src: fold,
    };
    build::push(f, row);
    give(f, from, reg(dst));
}

/// Branches on a test of the low bits of the fold.
fn branch_on(f: &mut Func, from: Label, cond: Cond, read: Width, fold: Reg) {
    let (yes, no) = (build::label(f), build::label(f));
    let test = Test::Int {
        cond,
        w: read,
        lhs: reg(fold),
        rhs: imm(0),
    };
    branch(f, from, test, yes, no);
    build::start(f, yes);
    give(f, yes, imm(7));
    build::start(f, no);
    give(f, no, imm(9));
}

fn lines(f: &Func, wanted: LaneOp) -> u32 {
    let mut found = 0;
    for k in 0..f.ninsts {
        if let Inst::Lanes { op, .. } = f.insts[k] {
            if lanes::same(op, wanted) {
                found += 1;
            }
        }
    }
    found
}

/// The shifts went and one line of top bits took their place.
fn asked(f: &Func) -> bool {
    lines(f, SHR) == 0 && lines(f, TOPS) == 1
}

/// That many shifts are left, and no line of top bits.
fn kept(f: &Func, shifts: u32) -> bool {
    lines(f, SHR) == shifts && lines(f, TOPS) == 0
}

fn shifts_of(w: Width) -> u32 {
    match w {
        Width::W8 => 3,
        Width::W16 => 2,
        _ => 1,
    }
}

/// Each way of reading a fold, of one word or of two.
fn read_at(r: &mut Run, w: Width, kind: Word) {
    let entry = open(&mut r.f, 1);
    let fold = two(&mut r.f, w, kind, kind);
    give_low(&mut r.f, entry, Width::W8, fold);
    assert!(asked(r.simplified(false)));
    let entry = open(&mut r.f, 1);
    let fold = one(&mut r.f, w, kind);
    give_low(&mut r.f, entry, w, fold);
    assert!(asked(r.simplified(false)));
    for cond in [Cond::Eq, Cond::Ne] {
        let entry = open(&mut r.f, 1);
        let fold = two(&mut r.f, w, kind, kind);
        branch_on(&mut r.f, entry, cond, w, fold);
        assert!(asked(r.simplified(false)));
    }
}

/// A machine with no line of top bits keeps the fold.
fn kept_without_tops(r: &mut Run, w: Width) {
    let entry = open(&mut r.f, 1);
    let fold = two(&mut r.f, w, Word::Set, Word::Set);
    give_low(&mut r.f, entry, Width::W8, fold);
    assert!(kept(r.simplified(false), shifts_of(w)));
}

/// What stays: words that hold no flags, and words read in two ways.
fn near_misses(r: &mut Run, w: Width) {
    let shifts = shifts_of(w);
    let entry = open(&mut r.f, 1);
    let fold = two(&mut r.f, w, Word::Mask, Word::Mask);
    give_low(&mut r.f, entry, Width::W8, fold);
    assert!(kept(r.simplified(false), shifts));
    let entry = open(&mut r.f, 1);
    let fold = two(&mut r.f, w, Word::Set, Word::Clear);
    give_low(&mut r.f, entry, Width::W8, fold);
    assert!(kept(r.simplified(false), shifts));
    let entry = open(&mut r.f, 1);
    let fold = two(&mut r.f, w, Word::Flipped, Word::Set);
    branch_on(&mut r.f, entry, Cond::Eq, Width::W8, fold);
    assert!(kept(r.simplified(false), shifts));
    let entry = open(&mut r.f, 1);
    let fold = two(&mut r.f, w, Word::Mixed, Word::Mixed);
    give_low(&mut r.f, entry, Width::W8, fold);
    assert!(kept(r.simplified(false), shifts));
}

/// A read of 16 bits of a fold of bytes sees the byte above the low one.
fn read_too_wide(r: &mut Run) {
    let entry = open(&mut r.f, 1);
    let fold = two(&mut r.f, Width::W8, Word::Set, Word::Set);
    give_low(&mut r.f, entry, Width::W16, fold);
    assert!(kept(r.simplified(false), 3));
}

/// Whether any of the values of that width at the first parameter equals the one at the second, or
/// with `pairs` any equals the one in the same place at the second.
fn search(f: &mut Func, w: Width, turns: u64, pairs: bool) {
    let entry = open(f, 2);
    let (i, x, y, hit, any) = (local(f), local(f), local(f), local(f), local(f));
    let (turn, exit) = (build::label(f), build::label(f));
    let scale = if w == Width::W8 { Scale::X1 } else { Scale::X2 };
    let value = |base: Reg| Addr {
        base: Base::Reg { reg: base },
        index: Index::Scaled { reg: i, scale },
        disp: 0,
    };
    set(f, i, imm(0));
    set(f, any, imm(0));
    if !pairs {
        load(f, w, y, at(OTHER, 0));
    }
    jump(f, entry, turn);
    build::start(f, turn);
    load(f, w, x, value(PLACE));
    if pairs {
        load(f, w, y, value(OTHER));
    }
    let test = Test::Int {
        cond: Cond::Eq,
        w,
        lhs: reg(x),
        rhs: reg(y),
    };
    build::push(f, Inst::Set { test, dst: hit });
    bin(f, BinOp::Or, any, reg(any), reg(hit));
    bin(f, BinOp::Add, i, reg(i), imm(1));
    branch(f, turn, words(Cond::Ult, i, imm(turns)), turn, exit);
    build::start(f, exit);
    give(f, exit, reg(any));
}

/// A short search goes in lanes, and a loop that compares two loads is unrolled as it was.
fn searches(r: &mut Run) {
    r.lanes.widths = [u64::MAX; 8];
    for (w, turns) in [(Width::W8, 8), (Width::W16, 4)] {
        search(&mut r.f, w, turns, false);
        let f = r.run(true, true);
        assert!(lines(f, LaneOp::Test { cond: Cond::Eq }) > 0 && loops(f) == 0);
        search(&mut r.f, w, turns, true);
        let f = r.run(true, true);
        assert!(lines(f, LaneOp::Test { cond: Cond::Eq }) == 0 && loops(f) == 0);
    }
}

/// A chain of flags keeps its order, though its first flag arrives late. A sum of carries does not.
fn flags_in_order(r: &mut Run) {
    for (op, cond, keeps) in [
        (BinOp::Add, Cond::Eq, true),
        (BinOp::Or, Cond::Ult, true),
        (BinOp::Add, Cond::Ult, false),
    ] {
        sum_of_flags(&mut r.f, op, cond);
        assert!(first_flag_late(r.simplified(false)) == keeps);
    }
}

/// A product by a sign needs no line that multiplies, and one by a word with more bits does.
fn signs(r: &mut Run) {
    for (by, products) in [(63, 0), (62, 1)] {
        times_sign(&mut r.f, by);
        assert!(scans::lines_of(r.simplified(false), BinOp::Mul) == products);
    }
}

pub fn cases(r: &mut Run) {
    let before = r.lanes;
    for w in [Width::W8, Width::W16, Width::W32] {
        kept_without_tops(r, w);
        lanes::add(&mut r.lanes, TOPS, w);
        read_at(r, w, Word::Set);
        read_at(r, w, Word::Clear);
        read_at(r, w, Word::Flipped);
        near_misses(r, w);
    }
    read_too_wide(r);
    searches(r);
    r.lanes = before;
    flags_in_order(r);
    signs(r);
}
