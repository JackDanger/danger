// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sums of four products of bytes, where one factor of each is a small number.

ghost { from Rattle.lanes_theory.specs.Lemmas.Multiplying.Dots use SmallPairs };
ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.types use BinOp, LaneOp, Operand, VectorOp };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost {
  from Rattle.simplify.specs.Walk.Told.Sides use
    DotOf, Parted, PartedNumber, SidesLive, Weighed, Weighs
};
ghost { from Rattle.simplify.specs.Walk.Told.Units use IsWord };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::lanes::choosing::masks::{AND, defined, is_word};
use crate::walk::lanes::sides::Sides;
use crate::walk::lanes::{Line, beside, sides};
use crate::walk::state::Walk;
use machine::Width;
use mid::{BinOp, LaneOp, Operand, Reg, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, same};
use support::word;

const MUL_ADD: LaneOp = LaneOp::Vector {
    op: VectorOp::MulAdd,
};

const MUL_ADD_BYTES: LaneOp = LaneOp::Vector {
    op: VectorOp::MulAddBytes,
};

const SHR: LaneOp = LaneOp::Vector { op: VectorOp::Shr };

const EVEN_BYTES: u64 = 0x00FF_00FF_00FF_00FF;

/// Whether the line keeps the even bytes of its left operand.
fn is_even_bytes(w: &Walk, line: Line) -> bool
    requires { WalkOk w.now × Live (out_of w.now) line.rhs }
    ensures {
        T result → (line.op ≡ LaneOp.Each BinOp.And) × IsWord w.now line.rhs 0x00FF00FF00FF00FF
    }
{
    lanes::same(line.op, AND) && is_word(w, line.rhs, EVEN_BYTES)
}

/// Whether the line moves the odd bytes of its left operand down.
fn is_odd_bytes(line: Line) -> bool
    ensures {
        T result
        → (line.op ≡ LaneOp.Vector VectorOp.Shr) × (line.w ≡ Width.W16) × (line.rhs ≡ Operand.Imm 8)
    }
{
    lanes::same(line.op, SHR) && line.w == Width::W16 && same(line.rhs, imm(8))
}

/// The word whose even bytes and whose odd bytes these are.
fn parted(w: &Walk, even: Operand, odd: Operand) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) even × Live (out_of w.now) odd }
    ensures { Parted w.now even odd result }
{
    let low = defined(w, even)?;
    let high = defined(w, odd)?;
    if is_even_bytes(w, low) && is_odd_bytes(high) && same(low.lhs, high.lhs) {
        Some(low.lhs)
    } else {
        None
    }
}

/// The same, as a number.
fn known(w: &Walk, even: Operand, odd: Operand) -> Option<u64>
    requires { WalkOk w.now × Live (out_of w.now) even × Live (out_of w.now) odd }
    ensures { PartedNumber w.now even odd result }
{
    let low = w.t.values.known_of(even);
    let high = defined(w, odd)?;
    let whole = w.t.values.known_of(high.lhs);
    if is_odd_bytes(high) && whole.is_exact() && low.is_exact() && low.lo == whole.lo & EVEN_BYTES {
        Some(whole.lo)
    } else {
        None
    }
}

/// Whether each two bytes come to at most 127, so that 255 times their sum fits 15 bits.
fn are_small(weights: u64) -> bool
    ensures { T result → SmallPairs weights }
{
    for k in 0..4u32 {
        let pair = weights >> (16 * k);
        if word::low(Width::W8, pair) + word::low(Width::W8, pair >> 8) > 127 {
            return false;
        }
    }
    true
}

/// Each 32-bit lane of the sum is the four bytes of that lane of `bytes`, weighed by the same four
/// bytes of `weights`.
#[derive(Clone, Copy)]
struct Dot {
    bytes: Operand,
    weights: u64,
}

fn dot_of(w: &Walk, line: Line) -> Option<Dot>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { DotOf w.now line result }
{
    let even = defined(w, line.lhs)?;
    let odd = defined(w, line.rhs)?;
    if !lanes::same(even.op, MUL_ADD) || !lanes::same(odd.op, MUL_ADD) {
        return None;
    }
    let bytes = parted(w, even.lhs, odd.lhs)?;
    let weights = known(w, even.rhs, odd.rhs)?;
    if are_small(weights) {
        Some(Dot { bytes, weights })
    } else {
        None
    }
}

/// The dot of the line on the other word of the vector register, or `own` where there is none, so
/// that `written` can write both side by side.
fn mate_of(w: &Walk, dst: Reg, line: Line, own: Dot) -> Dot
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
{
    let Some(other) = beside::mate(w, dst) else {
        return own;
    };
    let mate = Line {
        op: line.op,
        w: line.w,
        lhs: sides::with_mate(w, line.lhs, other.lhs).mate,
        rhs: sides::with_mate(w, line.rhs, other.rhs).mate,
    };
    match dot_of(w, mate) {
        Some(dot) => dot,
        None => own,
    }
}

/// The bytes of each side, weighed by a number for each, and added in two steps.
fn written(w: &mut Walk, bytes: Sides, own: u64, mate: u64) -> Sides
    requires { WalkOk w.old × SidesLive w.old bytes }
    ensures { Weighs w.old w.new bytes own result }
{
    let weights = Sides {
        own: sides::number(w, own).own,
        mate: sides::number(w, mate).own,
    };
    let pairs = sides::step(w, MUL_ADD_BYTES, Width::W8, bytes, weights);
    let ones = sides::number(w, lanes::units(Width::W16));
    sides::step(w, MUL_ADD, Width::W16, pairs, ones)
}

fn is_sum(line: Line) -> bool
    ensures { T result → (line.op ≡ LaneOp.Each BinOp.Add) × (line.w ≡ Width.W32) }
{
    lanes::same(line.op, LaneOp::Each { op: BinOp::Add }) && line.w == Width::W32
}

pub fn weighed(w: &mut Walk, dst: Reg, line: Line) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) line.lhs
        × Live (out_of w.old) line.rhs
    }
    ensures { Weighed w.old w.new dst line result }
{
    if !is_sum(line) || !lanes::has(&w.t.lanes, MUL_ADD_BYTES, Width::W8) {
        return None;
    }
    let own = dot_of(w, line)?;
    let mate = mate_of(w, dst, line, own);
    let bytes = sides::with_mate(w, own.bytes, mate.bytes);
    Some(written(w, bytes, own.weights, mate.weights).own)
}
