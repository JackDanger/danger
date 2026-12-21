// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A word of 64 bits becomes a float as the sum of two parts, each with half of the word in its low
//! digits. Where the word has no top bit, the conversion of a signed word gives the same float.

ghost { from Rattle.mid.types use Inst, Operand, Reg-Type as Reg };
ghost { from Rattle.simplify.specs.Walk.Between use Computed };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from Rattle.simplify.specs.Walk.Told.Joined use JoinsTo, Lowers, PartOf };

use crate::walk::lanes::choosing::masks::{defined, is_word};
use crate::walk::lanes::floats::relaned::cleared;
use crate::walk::lanes::picks::before_move;
use crate::walk::state::Walk;
use crate::walk::tables::value_table::{Change, OnFloats};
use crate::walk::tables::values::{class, def};
use crate::walk::words::casts;
use ids::Class;
use machine::{Float, Size, Width};
use mid::{FloatOp, Inst, LaneOp, Operand, Reg, VectorOp};
use mid_func::lanes;
use mid_func::operand::reg;

/// The upper halves of 2^84 and 2^52.
const TOPS: u64 = 0x4530_0000_4330_0000;

/// 2^84 + 2^52
const POWERS: u64 = 0x4530_0000_0010_0000;

/// The word whose lower or upper half `part` has below its half of `TOPS`.
fn word_of(w: &Walk, part: Reg, op: VectorOp) -> Option<Reg>
    requires { WalkOk w.now × Live (out_of w.now) (Operand.Reg part) }
    ensures { PartOf w.now part op result }
{
    let line = defined(w, reg(part))?;
    let Operand::Reg { reg: word } = line.lhs else {
        return None;
    };
    if lanes::same(line.op, LaneOp::Vector { op }) && line.w == Width::W32 {
        if is_word(w, line.rhs, TOPS) {
            return Some(word);
        }
    }
    None
}

/// The float from which `POWERS` was taken to make `x`.
fn before_powers(w: &Walk, x: Reg) -> Option<Reg>
    requires { WalkOk w.now × Live (out_of w.now) (Operand.Reg x) }
    ensures { Lowers w.now x result }
{
    let Inst::FloatBin {
        op: FloatOp::Sub,
        f: Float::F64,
        lhs,
        rhs,
        ..
    } = def(w.out, &w.t.values, reg(x))
    else {
        return None;
    };
    if is_word(w, reg(rhs), POWERS) {
        Some(lhs)
    } else {
        None
    }
}

/// The general register whose word the operation makes a float, if it has no top bit.
fn small_word(w: &Walk, of: OnFloats) -> Option<Reg>
    requires {
        WalkOk w.now
        × Live (out_of w.now) (Operand.Reg of.lhs)
        × Live (out_of w.now) (Operand.Reg of.rhs)
    }
    ensures { JoinsTo w.now of result }
{
    let (FloatOp::Add, Float::F64) = (of.op, of.f) else {
        return None;
    };
    let word = word_of(w, of.lhs, VectorOp::ZipLow)?;
    let upper = before_powers(w, of.rhs)?;
    if word_of(w, upper, VectorOp::ZipHigh)?.id != word.id {
        return None;
    }
    let from = before_move(w, word, Class::Float);
    let known = w.t.values.known_of(reg(from));
    if class(w.out, from) == Class::Int && known.hi < 1 << 63 {
        Some(from)
    } else {
        None
    }
}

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
    let Some(src) = small_word(w, of) else {
        return cleared::value(w, dst, of);
    };
    let (f, s) = (Float::F64, Size::S64);
    casts::changed(w, dst, Change::ToFloat { f, s }, src)
}
