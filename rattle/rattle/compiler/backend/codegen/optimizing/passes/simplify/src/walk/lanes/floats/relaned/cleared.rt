// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A float of 32 bits that a zip with 0 took from the low lane of a word. What reads the low lane
//! alone reads the word, and a sum moves in front of the zip, so that a tree of sums has one zip at
//! its end.

ghost { from Rattle.mid.types use Inst, Operand, Reg-Type as Reg };
ghost { from Rattle.simplify.specs.Walk.Between use Computed, Rounded };
ghost { from Rattle.simplify.specs.Walk.Storing use ToStore };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from Rattle.simplify.specs.Walk.Told.Singles use Cleared, PastZip, SameLow };
ghost { from RattleLemmas.Options use IfSome };

use crate::walk::divide;
use crate::walk::lanes::choosing::masks::defined;
use crate::walk::lanes::picks::before_move;
use crate::walk::lanes::{Line, found, numbered};
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::value_table::OnFloats;
use crate::walk::tables::values::{class, def};
use ids::Class;
use machine::{Float, Width};
use mid::{FloatOp, Inst, LaneOp, Operand, Reg, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, reg, same};

const ZIP: LaneOp = LaneOp::Vector {
    op: VectorOp::ZipLow,
};

/// The word whose low lane the operand is, with 0 above it.
pub fn word_of(w: &Walk, a: Operand) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { Cleared w.now a result }
{
    let line = defined(w, a)?;
    if lanes::same(line.op, ZIP) && line.w == Width::W32 && same(line.rhs, imm(0)) {
        Some(line.lhs)
    } else {
        None
    }
}

/// A word with the operand's low lane.
pub fn with_low_lane(w: &Walk, a: Operand) -> Operand
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { SameLow w.now a result }
{
    match word_of(w, a) {
        Some(word) => word,
        None => a,
    }
}

fn is_returned(w: &Walk, float: Reg) -> bool
    requires { WalkOk w.now × (float.id < (out_of w.now).nregs) }
{
    let is_result = matches!(def(w.out, &w.t.values, reg(float)), Inst::Call { .. });
    is_result && class(w.out, float) == Class::Float
}

/// What a store of this width may write in the place of the operand. A float that a move brought
/// from a general register is stored from there, where it may join its neighbor. The bits of a float
/// that a call gave are stored from the float.
pub fn to_store(w: &Walk, width: Width, a: Operand) -> Operand
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { ToStore w.now width a result }
{
    if width != Width::W32 {
        return a;
    }
    if let Operand::Reg { reg: word } = a {
        let from = before_move(w, word, Class::Float);
        if from.id != word.id {
            return reg(from);
        }
        let float = before_move(w, word, Class::Int);
        if float.id != word.id && is_returned(w, float) {
            return reg(float);
        }
    }
    with_low_lane(w, a)
}

/// A sum or a difference whose first operand is such a float, as a line on its word and a zip.
/// A product stays: some machines are slow on a subnormal number, which the other lane may hold.
fn sum(w: &mut Walk, dst: Reg, of: OnFloats) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) (Operand.Reg of.lhs)
        × Live (out_of w.old) (Operand.Reg of.rhs)
    }
    ensures { Rounded w.old w.new dst of result }
{
    let (FloatOp::Add | FloatOp::Sub, Float::F32) = (of.op, of.f) else {
        return None;
    };
    let op = LaneOp::Float { op: of.op };
    if w.stage != Stage::Last || !lanes::has(&w.t.lanes, op, Width::W32) {
        return None;
    }
    let line = Line {
        op,
        w: Width::W32,
        lhs: word_of(w, reg(of.lhs))?,
        rhs: with_low_lane(w, reg(of.rhs)),
    };
    let low = Line {
        op: ZIP,
        w: Width::W32,
        lhs: numbered(w, Dest::Fresh, line),
        rhs: imm(0),
    };
    Some(numbered(w, Dest::Reg { reg: dst }, low))
}

/// A word with the low lane of a pick that clears the other: its source, or that word's upper lane
/// in both, if a register has it.
fn under_pick(w: &Walk, a: Operand) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { IfSome result (SameLow w.now a) }
{
    let line = defined(w, a)?;
    if !same(line.rhs, imm(0)) {
        return None;
    }
    if lanes::same(line.op, LaneOp::Pick { low: 0, high: 2 }) {
        return Some(line.lhs);
    }
    if !lanes::same(line.op, LaneOp::Pick { low: 1, high: 2 }) {
        return None;
    }
    let upper = Line {
        op: LaneOp::Pick { low: 1, high: 1 },
        w: Width::W32,
        lhs: line.lhs,
        rhs: line.lhs,
    };
    found(w, upper)
}

/// The same operation, which reads only the low lane of its second operand. An operation on one
/// float names it twice, and stays.
fn past_zip(w: &Walk, of: OnFloats) -> OnFloats
    requires {
        WalkOk w.now
        × Live (out_of w.now) (Operand.Reg of.lhs)
        × Live (out_of w.now) (Operand.Reg of.rhs)
    }
    ensures { PastZip w.now of result }
{
    let Float::F32 = of.f else {
        return of;
    };
    if let FloatOp::Of { .. } = of.op {
        return of;
    }
    if let Some(Operand::Reg { reg: rhs }) = under_pick(w, reg(of.rhs)) {
        return OnFloats { rhs, ..of };
    }
    match word_of(w, reg(of.rhs)) {
        Some(Operand::Reg { reg: rhs }) => OnFloats { rhs, ..of },
        _ => of,
    }
}

/// An operation on floats, past a zip where it can go.
pub fn value(w: &mut Walk, dst: Reg, of: OnFloats) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) (Operand.Reg of.lhs)
        × Live (out_of w.old) (Operand.Reg of.rhs)
    }
    ensures {
        WalkOk w.new
        × ((d : Reg) → Computed w.old w.new dst (Inst.FloatBin of.op of.f d of.lhs of.rhs) result)
    }
{
    match sum(w, dst, of) {
        Some(value) => value,
        None => {
            let past = past_zip(w, of);
            divide::floats::value(w, dst, past)
        }
    }
}
