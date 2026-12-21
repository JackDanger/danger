// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An operation on `f32` as a line on lanes, and back. Mid's operation is stuck where its first
//! operand does not fit 32 bits, so it cannot run before its branch. The line can.

ghost { from Rattle.machine.types use Float };
ghost { from Rattle.mid.types use Operand };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Both as Both_, Holding, Live, Valued, WalkOk, out_of
};
ghost {
  from Rattle.simplify.specs.Walk.Told.Singles use
    Low, OneLane, Raised, Restored, Restoring, Single, Unmasked, masked_word, sign_of, sign_word
};
ghost { from Rattle.simplify.specs.Walk.Values use InTable };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::lanes::choosing::masks::{defined, is_word};
use crate::walk::lanes::{Line, moved, numbered};
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::value_table::OnFloats;
use crate::walk::tables::values::Values;
use machine::{Float, Width};
use mid::{BinOp, FloatOp, LaneOp, Operand, Reg};
use mid_func::lanes::{has, same};
use mid_func::operand::{imm, reg};

/// Whether the operation gives 0 of two zeros.
pub fn keeps_zero(op: LaneOp) -> bool
    ensures { T result → OneLane op }
{
    match op {
        LaneOp::Float { op: FloatOp::Add } => true,
        LaneOp::Float { op: FloatOp::Sub } => true,
        LaneOp::Float { op: FloatOp::Mul } => true,
        LaneOp::Each { op: BinOp::Xor } => true,
        _ => false,
    }
}

fn fit(v: &Values, a: Operand, b: Operand) -> bool
    requires { InTable a × InTable b }
    ensures { T result → Low v.now a × Low v.now b }
{
    v.known_of(a).fits(Width::W32) && v.known_of(b).fits(Width::W32)
}

/// Whether the line works on one lane, the other being 0.
pub fn is_single(v: &Values, line: Line) -> bool
    requires { InTable line.lhs × InTable line.rhs }
    ensures { T result → Single v.now line }
{
    line.w == Width::W32 && keeps_zero(line.op) && fit(v, line.lhs, line.rhs)
}

/// The line, in a block whose operations on `f32` the walk writes as lines on lanes.
pub fn as_line(w: &Walk, of: OnFloats) -> Option<Line>
    requires {
        WalkOk w.now
        × Live (out_of w.now) (Operand.Reg of.lhs)
        × Live (out_of w.now) (Operand.Reg of.rhs)
    }
    ensures { Raised w.now of result }
{
    let line = Line {
        op: LaneOp::Float { op: of.op },
        w: Width::W32,
        lhs: reg(of.lhs),
        rhs: reg(of.rhs),
    };
    let wanted = w.t.is_raised(w.block) && of.f == Float::F32;
    if wanted && has(&w.t.lanes, line.op, line.w) && is_single(&w.t.values, line) {
        Some(line)
    } else {
        None
    }
}

const AND: LaneOp = LaneOp::Each { op: BinOp::And };

/// The bits of the low lane.
const LOW: u64 = 0xffff_ffff;

/// Whether any operation on `f32` goes by a line and a mask, in such a block.
pub fn is_masked(w: &Walk, of: OnFloats) -> bool
    requires { WalkOk w.now }
    ensures { T result → of.f ≡ Float.F32 }
{
    let op = LaneOp::Float { op: of.op };
    w.t.is_raised(w.block)
        && of.f == Float::F32
        && has(&w.t.lanes, op, Width::W32)
        && has(&w.t.lanes, AND, Width::W32)
}

/// The low lane of the line, which drops what the operation made of the other lane.
pub fn masked(w: &mut Walk, dest: Dest, of: OnFloats) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) (Operand.Reg of.lhs)
        × Live (out_of w.old) (Operand.Reg of.rhs)
    }
    ensures {
        Valued w.old w.new dest
          (Both_ (Operand.Reg of.lhs) (Operand.Reg of.rhs))
          (masked_word of)
          result
    }
{
    let line = Line {
        op: LaneOp::Float { op: of.op },
        w: Width::W32,
        lhs: reg(of.lhs),
        rhs: reg(of.rhs),
    };
    let both = numbered(w, Dest::Fresh, line);
    let mask = moved(w, Dest::Fresh, imm(LOW));
    let low = Line {
        op: AND,
        w: Width::W32,
        lhs: both,
        rhs: reg(mask),
    };
    numbered(w, dest, low)
}

/// The operation of which the line keeps the low lane, in the last walk.
fn unmasked(w: &Walk, line: Line) -> Option<OnFloats>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { Unmasked w.now line result }
{
    if w.stage != Stage::Last || !same(line.op, AND) || !is_word(w, line.rhs, LOW) {
        return None;
    }
    let Some(
        Line {
            op: LaneOp::Float { op },
            w: Width::W32,
            lhs: Operand::Reg { reg: lhs },
            rhs: Operand::Reg { reg: rhs },
        },
    ) = defined(w, line.lhs)
    else {
        return None;
    };
    if fit(&w.t.values, reg(lhs), reg(lhs)) {
        let f = Float::F32;
        Some(OnFloats { op, f, lhs, rhs })
    } else {
        None
    }
}

/// Whether a float's sign turns by a line: an `f32` in such a block, and an `f64` in the last walk,
/// so that the sign's bit can stay in a register round a loop.
pub fn turns_sign(w: &Walk, f: Float) -> bool
    requires { WalkOk w.now }
{
    let wanted = match f {
        Float::F32 => w.t.is_raised(w.block),
        Float::F64 => w.stage == Stage::Last,
    };
    wanted && has(&w.t.lanes, LaneOp::Each { op: BinOp::Xor }, Width::W32)
}

pub fn sign_bit(f: Float) -> u64
    ensures { result ≡ sign_of f }
{
    match f {
        Float::F32 => 1 << 31,
        Float::F64 => 1 << 63,
    }
}

/// The line that turns the sign.
pub fn negated(w: &mut Walk, dest: Dest, f: Float, src: Reg) -> Operand
    requires { WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) (Operand.Reg src) }
    ensures { Valued w.old w.new dest (Holding (Operand.Reg src)) (sign_word f src) result }
{
    let sign = moved(w, Dest::Fresh, imm(sign_bit(f)));
    let line = Line {
        op: LaneOp::Each { op: BinOp::Xor },
        w: Width::W32,
        lhs: reg(src),
        rhs: reg(sign),
    };
    numbered(w, dest, line)
}

/// The operation again, in the last walk.
fn unraised(w: &Walk, line: Line) -> Option<OnFloats>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { Restored w.now line result }
{
    let (LaneOp::Float { op }, Operand::Reg { reg: lhs }, Operand::Reg { reg: rhs }) = (
        line.op, line.lhs, line.rhs,
    ) else {
        return None;
    };
    if w.stage == Stage::Last && is_single(&w.t.values, line) {
        let f = Float::F32;
        Some(OnFloats { op, f, lhs, rhs })
    } else {
        None
    }
}

/// The operation on `f32` that the line stands for, in the last walk.
pub fn as_float(w: &Walk, line: Line) -> Option<OnFloats>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { Restoring w.now line result }
{
    match unraised(w, line) {
        Some(of) => Some(of),
        None => unmasked(w, line),
    }
}
