// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An operation on floats that code did a lane at a time, as one line on lanes, and a lane that
//! left its vector register by way of a general one.

pub mod cleared;
pub mod packed;

ghost { from Rattle.mid.types use Operand };
ghost { from Rattle.simplify.specs.Walk.Between use Rounded };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from Rattle.simplify.specs.Walk.Told.Singles use FloatIs, HighIn, LaneIn, TakesLane };
ghost { from Rattle.simplify.specs.Walk.Told.Units use HalvesLine };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::lanes::choosing::masks::defined;
use crate::walk::lanes::picks::{before_move, loaded};
use crate::walk::lanes::{Line, from_lanes, numbered};
use crate::walk::memory::address::{Step, offset_addr};
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::value_table::OnFloats;
use crate::walk::tables::values::{class, def};
use ids::Class;
use machine::{Float, FloatUn, Size, Width};
use mid::{BinOp, FloatOp, Inst, LaneOp, Operand, Reg, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, reg, same};
use support::word;

/// The word whose low lane the float is.
fn low_of(w: &Walk, x: Reg) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) (Operand.Reg x) }
    ensures { LaneIn w.now x 0 result }
{
    let bits = before_move(w, x, Class::Float);
    let Inst::Zext {
        from: Width::W32,
        src,
        ..
    } = def(w.out, &w.t.values, reg(bits))
    else {
        return None;
    };
    from_lanes(w, reg(src))
}

/// The word before a mask that keeps its high half, or the word itself where no such mask wrote it.
fn kept_high(w: &Walk, word: Operand) -> Operand
    requires { WalkOk w.now × Live (out_of w.now) word }
    ensures { HighIn w.now word result }
{
    if let Inst::Bin {
        op: BinOp::And,
        s: Size::S64,
        lhs,
        rhs,
        ..
    } = def(w.out, &w.t.values, word)
    {
        let mask = w.t.values.known_of(rhs);
        if mask.is_exact() && mask.lo >> 32 == 0xFFFF_FFFF {
            return lhs;
        }
    }
    word
}

/// The word whose high lane the float is.
fn high_of(w: &Walk, x: Reg) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) (Operand.Reg x) }
    ensures { LaneIn w.now x 1 result }
{
    let bits = before_move(w, x, Class::Float);
    let Inst::Bin {
        op: BinOp::Shr,
        s: Size::S64,
        lhs,
        rhs: Operand::Imm { bits: 32 },
        ..
    } = def(w.out, &w.t.values, reg(bits))
    else {
        return None;
    };
    from_lanes(w, kept_high(w, lhs))
}

/// The word of which a load brought lane `nth`, if a vector register holds what memory has there.
fn from_memory(w: &Walk, x: Reg, nth: u8) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) (Operand.Reg x) × (nth < 2) }
    ensures { LaneIn w.now x nth result }
{
    let Inst::Load { addr: at, .. } = def(w.out, &w.t.values, reg(x)) else {
        return None;
    };
    if !same(loaded(w, Class::Float, Width::W32, at)?, reg(x)) {
        return None;
    }
    let back = word::neg(4 * nth as u64);
    let Step::To { addr } = offset_addr(at.base, at.index, at.disp, back) else {
        return None;
    };
    loaded(w, Class::Float, Width::W64, addr)
}

/// Whether the low lane of the line's result is lane `nth` of its first operand.
fn takes_lane(line: Line, nth: u8) -> bool
    requires { nth < 2 }
    ensures { T result → TakesLane line nth }
{
    match line.op {
        LaneOp::Pick { low, high } => low == nth && high < 4,
        LaneOp::Vector {
            op: VectorOp::ZipLow,
        } => nth == 0 && line.w == Width::W32,
        LaneOp::Vector { op: VectorOp::Shr } => {
            nth == 1 && line.w == Width::W64 && same(line.rhs, imm(32))
        }
        _ => false,
    }
}

/// The word of which the float is lane `nth`.
pub fn word_with(w: &Walk, x: Reg, nth: u8) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) (Operand.Reg x) × (nth < 2) }
    ensures { LaneIn w.now x nth result }
{
    if let Some(word) = from_memory(w, x, nth) {
        return Some(word);
    }
    if let Some(line) = defined(w, reg(x)) {
        if takes_lane(line, nth) {
            return Some(line.lhs);
        }
    }
    if nth == 0 {
        low_of(w, x)
    } else {
        high_of(w, x)
    }
}

/// The operation on `f32` that wrote the operand.
pub fn single(w: &Walk, a: Operand) -> Option<OnFloats>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { FloatIs w.now a result }
{
    match def(w.out, &w.t.values, a) {
        Inst::FloatBin {
            op,
            f: Float::F32,
            lhs,
            rhs,
            ..
        } => Some(OnFloats {
            op,
            f: Float::F32,
            lhs,
            rhs,
        }),
        _ => None,
    }
}

/// The line that gives half a word which came from a vector register, for a move back to one.
pub fn of_half(w: &Walk, word: Operand) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) word }
    ensures { HalvesLine w.now word result }
{
    let line = match def(w.out, &w.t.values, word) {
        Inst::Zext {
            from: Width::W32,
            src,
            ..
        } => Line {
            op: LaneOp::Vector {
                op: VectorOp::ZipLow,
            },
            w: Width::W32,
            lhs: from_lanes(w, reg(src))?,
            rhs: imm(0),
        },
        Inst::Bin {
            op: BinOp::Shr,
            s: Size::S64,
            lhs,
            rhs: Operand::Imm { bits: 32 },
            ..
        } => Line {
            op: LaneOp::Vector { op: VectorOp::Shr },
            w: Width::W64,
            lhs: from_lanes(w, kept_high(w, lhs))?,
            rhs: imm(32),
        },
        _ => return None,
    };
    if lanes::has(&w.t.lanes, line.op, line.w) {
        Some(line)
    } else {
        None
    }
}

/// Whether a line on the word moves nothing: a line wrote it, or a load brought it to a vector
/// register. A root of a load stays as it is.
fn in_lanes(w: &Walk, word: Reg, op: FloatUn) -> bool
    requires { WalkOk w.now × Live (out_of w.now) (Operand.Reg word) }
{
    match def(w.out, &w.t.values, reg(word)) {
        Inst::Lanes { .. } => true,
        Inst::Load { w: Width::W64, .. } => match op {
            FloatUn::Sqrt => false,
            _ => class(w.out, word) == Class::Float,
        },
        _ => false,
    }
}

/// An operation on the one double of a word that a line on lanes made, or a rounding of one loaded
/// whole.
pub fn of_double(w: &mut Walk, dst: Reg, of: OnFloats) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) (Operand.Reg of.lhs)
        × Live (out_of w.old) (Operand.Reg of.rhs)
    }
    ensures { Rounded w.old w.new dst of result }
{
    let FloatOp::Of { op: rounding } = of.op else {
        return None;
    };
    let Float::F64 = of.f else {
        return None;
    };
    let op = LaneOp::Float { op: of.op };
    if w.stage == Stage::Early || !lanes::has(&w.t.lanes, op, Width::W64) {
        return None;
    }
    if !in_lanes(w, of.rhs, rounding) {
        return None;
    }
    let word = Operand::Reg { reg: of.rhs };
    let line = Line {
        op,
        w: Width::W64,
        lhs: word,
        rhs: word,
    };
    Some(numbered(w, Dest::Reg { reg: dst }, line))
}
