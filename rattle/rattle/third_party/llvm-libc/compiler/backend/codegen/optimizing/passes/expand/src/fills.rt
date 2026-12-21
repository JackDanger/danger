//===-- Memset implementation for x86_64 ------------------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! A range of equal bytes whose length is in a register. It stores a piece at each end, and where
//! they leave a gap one loop fills it from a boundary on.

ghost { from Rattle.expand.specs.View use Paces, both_of, fill_of };
ghost {
  from Rattle.expand_theory.specs.Lemmas.Bulk.Fills.Stated use Ending, Fills, Worded, pairs, stored
};
ghost { from Rattle.expand_theory.specs.Running use Begun, Closing, Into, Lines };
ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid.types use Inst };
ghost { from RattleLemmas.Widths use bytes };
ghost { from std.Option use none, some };

use crate::bulk::{ONES, at, past};
use crate::emit::{bin, bin_to, branch, into_new, test};
use crate::moves::less;
use ids::{Class, Label};
use machine::{Size, Width};
use mid::{Addr, BinOp, Cond, Func, Inst, LaneSet, Operand, Reg, Term};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use support::word;

/// The bytes that a vector register holds.
const VECTOR: u32 = 16;

/// Where the bytes go, a word of eight of them, and how many they are.
#[derive(Clone, Copy)]
pub struct Fill {
    pub to: Reg,
    pub word: Operand,
    pub len: Reg,
}

/// Two registers that hold the word: the halves of a vector register, where there are such.
#[derive(Clone, Copy)]
struct Both {
    low: Reg,
    high: Reg,
}

/// The fewest and the most bytes, and how the long fills go, in vectors of 16 bytes. A turn of the
/// loop stores `piece`, from a multiple of `boundary` on, and with no loop each end takes up to
/// `ends`. The boundary is the widest vector, since later passes join neighboring stores.
#[derive(Clone, Copy)]
struct Gait {
    least: u32,
    most: u64,
    piece: u32,
    boundary: u32,
    ends: u32,
}

/// A known length takes no test, so it goes further with no loop. A fill by plain words takes
/// shorter turns.
fn gait_for(least: u32, most: u64, set: &LaneSet) -> Gait
    ensures { Paces result × (result.least ≡ least) × (result.most ≡ most) }
{
    let (piece, boundary) = if !lanes::is_empty(set) {
        (8, 2)
    } else {
        (4, 1)
    };
    Gait {
        least,
        most,
        piece,
        boundary,
        ends: if least as u64 == most { 8 } else { piece - 1 },
    }
}

fn copy_of(out: &mut Func, class: Class, src: Operand) -> Reg
    requires { Sized out.old }
    ensures { Sized out.new × Into out.old out.new (Inst.Move result src) result }
{
    let dst = build::fresh(out, class);
    build::push(out, Inst::Move { dst, src });
    dst
}

/// A word that holds the lowest byte of `value` eight times.
pub fn word_of(out: &mut Func, value: Operand) -> Operand
    requires { Sized out.old }
    ensures { Sized out.new × Worded out.old out.new value result }
{
    match value {
        Operand::Imm { bits } => imm((bits & 0xff) * ONES),
        Operand::Reg { .. } => {
            let whole = into_new(out, value);
            let byte = bin(out, BinOp::And, Size::S64, whole, imm(0xff));
            let ones = into_new(out, imm(ONES));
            reg(bin(out, BinOp::Mul, Size::S64, byte, reg(ones)))
        }
    }
}

fn store(out: &mut Func, w: Width, start: Addr, disp: u32, src: Operand)
    requires { Sized out.old × (disp < 1024) }
    ensures { Sized out.new × Lines out.old out.new (stored w start disp src ∷ []) }
{
    let addr = Addr {
        base: start.base,
        index: start.index,
        disp: disp as i32,
    };
    build::push(out, Inst::Store { w, addr, src });
}

fn piece(out: &mut Func, start: Addr, vectors: u32, b: Both)
    requires { Sized out.old × (vectors ≤ 64) }
    ensures { Sized out.new × Lines out.old out.new (pairs start (both_of b) vectors) }
{
    for k in 0..vectors {
        store(out, Width::W64, start, VECTOR * k, reg(b.low));
        store(out, Width::W64, start, VECTOR * k + 8, reg(b.high));
    }
}

/// Ends `block` with a word of width `w` at each end.
fn two_words(out: &mut Func, block: Label, f: Fill, w: Width, next: Label)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id
            (Fills (fill_of f) none out.old.nregs (bytes (width w)) (2 * bytes (width w)) next.id)
    }
{
    store(out, w, at(f.to), 0, f.word);
    let size = imm(word::bytes(w) as u64);
    let last = bin(out, BinOp::Sub, Size::S64, f.len, size);
    store(out, w, past(f.to, last, 0), 0, f.word);
    build::end(out, block, Term::Jump { to: next });
}

/// Ends `block` with a fill of 4 to 16 bytes.
fn narrow(out: &mut Func, block: Label, f: Fill, next: Label)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id (Fills (fill_of f) none out.old.nregs 4 16 next.id)
    }
{
    let eight = build::label(out);
    let four = build::label(out);
    branch(out, block, test(Cond::Ule, f.len, imm(7)), four, eight);
    build::start(out, four);
    two_words(out, four, f, Width::W32, next);
    build::start(out, eight);
    two_words(out, eight, f, Width::W64, next);
}

/// Ends `block` with a piece that starts at `last` and ends with the range.
fn last_piece(out: &mut Func, block: Label, f: Fill, b: Both, last: Reg, vectors: u32, next: Label)
    requires { Sized out.old × (block.id < BLOCKS) × (vectors ≤ 8) × Begun out.old block.id }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id (Ending (fill_of f) (both_of b) last vectors next.id)
    }
{
    piece(out, past(f.to, last, 0), vectors, b);
    build::end(out, block, Term::Jump { to: next });
}

/// Ends `block` with a piece at each end.
fn two(out: &mut Func, block: Label, f: Fill, b: Both, vectors: u32, next: Label)
    requires { Sized out.old × (block.id < BLOCKS) × (vectors ≤ 8) × Begun out.old block.id }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id (
            Fills
              (fill_of f)
              (some (both_of b))
              out.old.nregs
              (16 * vectors)
              (32 * vectors)
              next.id)
    }
{
    piece(out, at(f.to), vectors, b);
    let size = imm((VECTOR * vectors) as u64);
    let last = bin(out, BinOp::Sub, Size::S64, f.len, size);
    last_piece(out, block, f, b, last, vectors, next);
}

/// Ends `block` with a fill of a piece or more.
fn long(out: &mut Func, block: Label, f: Fill, b: Both, g: Gait, next: Label)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id × Paces g }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id
            (Fills (fill_of f) (some (both_of b)) out.old.nregs (16 * g.piece) (2 ^ 64) next.id)
    }
{
    let turn = imm((VECTOR * g.piece) as u64);
    let boundary = (VECTOR * g.boundary) as u64;
    piece(out, at(f.to), g.boundary, b);
    let last = bin(out, BinOp::Sub, Size::S64, f.len, turn);
    let over = bin(out, BinOp::And, Size::S64, f.to, imm(boundary - 1));
    let done = less(out, imm(boundary), over);
    let after = build::label(out);
    let top = build::label(out);
    let more = test(Cond::Ult, done, reg(last));
    branch(out, block, more, top, after);
    build::start(out, top);
    piece(out, past(f.to, done, 0), g.piece, b);
    bin_to(out, BinOp::Add, Size::S64, done, done, turn);
    branch(out, top, more, top, after);
    build::start(out, after);
    last_piece(out, after, f, b, last, g.piece, next);
}

/// Ends `block` with a fill of that many vectors or more.
fn wide(out: &mut Func, mut block: Label, f: Fill, b: Both, mut vectors: u32, g: Gait, next: Label)
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × Paces g
        × (1 ≤ vectors)
        × (vectors ≤ 16)
    }
    ensures {
        Sized out.new
        × ((least : ℕ)
            → 16 * vectors ≤ least
            → g.least ≤ least
            → Closing out.old out.new block.id
                (Fills (fill_of f) (some (both_of b)) out.old.nregs least g.most next.id))
    }
{
    'sizes: while vectors <= g.ends {
        let covered = 2 * VECTOR * vectors;
        if g.most <= covered as u64 {
            return two(out, block, f, b, vectors, next);
        }
        if g.least > covered {
            vectors *= 2;
            continue;
        }
        let more = build::label(out);
        let few = build::label(out);
        let fits = test(Cond::Ule, f.len, imm(covered as u64));
        branch(out, block, fits, few, more);
        build::start(out, few);
        two(out, few, f, b, vectors, next);
        build::start(out, more);
        block = more;
        vectors *= 2;
    }
    long(out, block, f, b, g, next);
}

/// Ends `block` with a fill of 16 bytes or more.
fn by_vectors(out: &mut Func, block: Label, f: Fill, g: Gait, is_plain: bool, next: Label)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id × Paces g }
    ensures {
        Sized out.new
        × ((least : ℕ)
            → 16 ≤ least
            → g.least ≤ least
            → Closing out.old out.new block.id
                (Fills (fill_of f) none out.old.nregs least g.most next.id))
    }
{
    let low = copy_of(out, if is_plain { Class::Int } else { Class::Low }, f.word);
    let high = copy_of(out, if is_plain { Class::Int } else { Class::High }, f.word);
    wide(out, block, f, Both { low, high }, 1, g, next);
}

/// Ends `block` with a fill of `least` to `most` bytes, which goes on to `next`.
pub fn spell(
    out: &mut Func,
    block: Label,
    f: Fill,
    least: u32,
    most: u64,
    set: &LaneSet,
    next: Label,
)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id × (4 ≤ least) }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id (Fills (fill_of f) none out.old.nregs least most next.id)
    }
{
    let g = gait_for(least, most, set);
    let is_plain = lanes::is_empty(set);
    if least >= VECTOR {
        return by_vectors(out, block, f, g, is_plain, next);
    }
    let more = build::label(out);
    let few = build::label(out);
    let short = test(Cond::Ule, f.len, imm(VECTOR as u64 - 1));
    branch(out, block, short, few, more);
    build::start(out, few);
    narrow(out, few, f, next);
    build::start(out, more);
    by_vectors(out, more, f, g, is_plain, next);
}

/// The longest fill that `spell_for` gives a path with no loop.
pub const MAX_EXPECTED: u32 = 1024;

/// Ends `block` with that many vectors from the start on, and one more that ends with the range.
fn in_a_row(out: &mut Func, block: Label, f: Fill, vectors: u32, next: Label)
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × (1 ≤ vectors)
        × (vectors ≤ 64)
        × Begun out.old block.id
    }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id
            (Fills (fill_of f) none out.old.nregs (16 * vectors) (16 * vectors + 16) next.id)
    }
{
    let low = copy_of(out, Class::Int, f.word);
    let high = copy_of(out, Class::Int, f.word);
    let b = Both { low, high };
    piece(out, at(f.to), vectors, b);
    let last = bin(out, BinOp::Sub, Size::S64, f.len, imm(VECTOR as u64));
    last_piece(out, block, f, b, last, 1, next);
}

/// Ends `block` with a fill of that many vectors or more.
fn from_row(out: &mut Func, block: Label, f: Fill, vectors: u32, set: &LaneSet, next: Label)
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (1 ≤ vectors)
        × (vectors ≤ 64)
    }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id
            (Fills (fill_of f) none out.old.nregs (16 * vectors) (2 ^ 64 - 1) next.id)
    }
{
    let more = build::label(out);
    let few = build::label(out);
    let fits = test(Cond::Ule, f.len, imm((VECTOR * vectors + VECTOR) as u64));
    branch(out, block, fits, few, more);
    build::start(out, few);
    in_a_row(out, few, f, vectors, next);
    build::start(out, more);
    spell(out, more, f, VECTOR, u64::MAX, set, next);
}

/// As `spell` with no upper limit. A fill of exactly `expected` bytes has no loop, so a walk that
/// knows the length can drop every other path.
pub fn spell_for(
    out: &mut Func,
    block: Label,
    f: Fill,
    least: u32,
    expected: u32,
    set: &LaneSet,
    next: Label,
)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id × (4 ≤ least) }
    ensures {
        Sized out.new
        × Closing out.old out.new block.id
            (Fills (fill_of f) none out.old.nregs least (2 ^ 64 - 1) next.id)
    }
{
    if expected <= VECTOR || expected > MAX_EXPECTED {
        return spell(out, block, f, least, u64::MAX, set, next);
    }
    let vectors = (expected - 1) / VECTOR;
    let more = build::label(out);
    let few = build::label(out);
    let short = test(Cond::Ule, f.len, imm((VECTOR * vectors - 1) as u64));
    branch(out, block, short, few, more);
    build::start(out, few);
    spell(out, few, f, least, u64::MAX, set, next);
    build::start(out, more);
    from_row(out, more, f, vectors, set, next);
}
