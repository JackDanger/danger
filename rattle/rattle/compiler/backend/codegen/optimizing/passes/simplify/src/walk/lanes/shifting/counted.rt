// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A shift by a count in each lane, where one register gave all the counts.

ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.mid.types use BinOp, VectorOp };
ghost { from Rattle.simplify.specs.Walk.Told use Holding, Live, Valued, WalkOk, out_of, word_of };
ghost { from Rattle.simplify.specs.Walk.Told.Apart use mask_at };
ghost { from Rattle.simplify.specs.Walk.Told.Counts use CountedIf, SpreadWhole };
ghost { from Rattle.simplify.specs.Walk.Told.Totals use MovedFrom };
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };

use crate::walk::arith;
use crate::walk::lanes::choosing::masks::AND;
use crate::walk::lanes::picks::before_move;
use crate::walk::lanes::shifting::shifts;
use crate::walk::lanes::sides::Sides;
use crate::walk::lanes::{Line, beside, moved, numbered, shift_of, sides};
use crate::walk::state::{Dest, Walk, held};
use crate::walk::tables::values::{class, def};
use ids::Class;
use machine::{Size, Width};
use mid::{BinOp, Inst, LaneOp, Operand, Reg, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, reg, same};

/// The general register that holds the word.
fn in_general(w: &Walk, word: Operand) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) word }
    ensures { MovedFrom w.now word result }
{
    let Operand::Reg { reg: held } = word else {
        return None;
    };
    let from = before_move(w, held, Class::Float);
    if class(w.out, from) == Class::Int {
        Some(reg(from))
    } else {
        None
    }
}

/// The number that stands whole in each lane of the word, by a product with `units`.
fn whole_in_lanes(w: &Walk, width: Width, word: Operand) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) word }
    ensures { SpreadWhole w.now width word result }
{
    let Inst::Bin {
        op: BinOp::Mul,
        s: Size::S64,
        lhs,
        rhs,
        ..
    } = def(w.out, &w.t.values, in_general(w, word)?)
    else {
        return None;
    };
    let k = w.t.values.known_of(rhs);
    let fits = w.t.values.known_of(lhs).fits(width);
    if k.is_exact() && k.lo == lanes::units(width) && fits {
        Some(lhs)
    } else {
        None
    }
}

/// Whether the line on the other word of the register, if there is one, has the same count.
fn mate_counts(w: &Walk, dst: Reg, width: Width, count: Operand) -> bool
    requires { WalkOk w.now }
{
    let Some(other) = beside::mate(w, dst) else {
        return true;
    };
    if !w.t.table.holds(&w.analyses.dom, other.rhs, w.block) {
        return false;
    }
    match whole_in_lanes(w, width, other.rhs) {
        Some(theirs) => same(theirs, count),
        None => false,
    }
}

/// Where one number gives each count, a shift by that number replaces the shift by lane, which
/// takes ten instructions. No cut is needed: from 16 on both leave 0 or the sign.
pub fn by_one_number(w: &mut Walk, dst: Reg, line: Line) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) line.lhs
        × Live (out_of w.old) line.rhs
    }
    ensures { CountedIf w.old w.new dst line result }
{
    let LaneOp::Vector { op: by_lane } = line.op else {
        return None;
    };
    let by = shifts::plain_shift(by_lane)?;
    let op = LaneOp::Vector { op: by };
    if line.w != Width::W16 || !lanes::has(&w.t.lanes, op, line.w) {
        return None;
    }
    let count = whole_in_lanes(w, line.w, line.rhs)?;
    if !mate_counts(w, dst, line.w, count) {
        return None;
    }
    let rhs = reg(moved(w, Dest::Fresh, count));
    Some(numbered(w, Dest::Reg { reg: dst }, Line { op, rhs, ..line }))
}

/// The general operation that shifts as `by` does, to the left or to the right.
fn plain_shift(by: VectorOp) -> BinOp
    requires { (by ≡ VectorOp.Shl) ⊎ (by ≡ VectorOp.Shr) }
    ensures { (by ≡ VectorOp.Shl → result ≡ BinOp.Shl) × (by ≡ VectorOp.Shr → result ≡ BinOp.Shr) }
{
    match by {
        VectorOp::Shl => BinOp::Shl,
        VectorOp::Shr => BinOp::Shr,
        _ => unreachable!(),
    }
}

/// In each byte of a word, the bits that a shift by `count` leaves. `count` is below 8.
fn mask_of(w: &mut Walk, each: BinOp, count: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) count }
    ensures {
        Valued w.old w.new Dest.Fresh
          (Holding count)
          (word_of (λ ρ. mask_at each (operand ρ count)))
          result
    }
{
    let ones = held(w, imm(0xFF));
    let left = arith::plain(w, Dest::Fresh, each, Size::S64, ones, count);
    let byte = arith::plain(w, Dest::Fresh, BinOp::And, Size::S64, left, imm(0xFF));
    let units = held(w, imm(lanes::units(Width::W8)));
    arith::plain(w, Dest::Fresh, BinOp::Mul, Size::S64, byte, units)
}

/// Bytes shift as lanes of 16 bits, and keep the bits that stayed in their own byte.
pub fn of_bytes(w: &mut Walk, dst: Reg, line: Line) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) line.lhs
        × Live (out_of w.old) line.rhs
    }
    ensures { CountedIf w.old w.new dst line result }
{
    let by = shift_of(line.op)?;
    let op = LaneOp::Vector { op: by };
    if line.w != Width::W8 || by == VectorOp::Sar {
        return None;
    }
    let count = whole_in_lanes(w, line.w, line.rhs)?;
    if !lanes::has(&w.t.lanes, op, Width::W16) || !mate_counts(w, dst, line.w, count) {
        return None;
    }
    let mate = match beside::mate(w, dst) {
        Some(other) => other.lhs,
        None => line.lhs,
    };
    let of = sides::with_mate(w, line.lhs, mate);
    let cut = arith::plain(w, Dest::Fresh, BinOp::And, Size::S64, count, imm(7));
    let bytes = mask_of(w, plain_shift(by), cut);
    let mask = reg(moved(w, Dest::Fresh, bytes));
    let rhs = reg(moved(w, Dest::Fresh, cut));
    let by_count = Sides {
        own: rhs,
        mate: rhs,
    };
    let wide = sides::step(w, op, Width::W16, of, by_count);
    let kept = Sides {
        own: mask,
        mate: mask,
    };
    Some(sides::step(w, AND, Width::W8, wide, kept).own)
}
