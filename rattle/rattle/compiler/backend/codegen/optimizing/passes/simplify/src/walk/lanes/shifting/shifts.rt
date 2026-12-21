// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Shifts by a count in each lane, where the counts are known.

ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of, values_of };
ghost { from Rattle.simplify.specs.Walk.Told.Counts use PowersOf, ShiftFor, ShiftsLeft };
ghost { from Rattle.simplify.specs.Walk.Told.Units use SameIf, Unshifted };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::lanes::choosing::masks::defined;
use crate::walk::lanes::{Line, beside};
use crate::walk::state::Walk;
use machine::Width;
use mid::{BinOp, LaneOp, Operand, Reg, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, same};
use support::word;

/// The shift by one number that stands for a shift by lane.
pub fn plain_shift(by: VectorOp) -> Option<VectorOp>
    ensures { ShiftFor by result }
{
    match by {
        VectorOp::ShlBy => Some(VectorOp::Shl),
        VectorOp::ShrBy => Some(VectorOp::Shr),
        VectorOp::SarBy => Some(VectorOp::Sar),
        _ => None,
    }
}

/// The shift by one number, where each lane has that count and the machine has the shift. A count
/// of 64 or more stays a shift by lane, since selection takes no larger number.
pub fn by_number(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    let LaneOp::Vector { op } = line.op else {
        return None;
    };
    let Some(op) = plain_shift(op) else {
        return None;
    };
    let op = LaneOp::Vector { op };
    let k = w.t.values.known_of(line.rhs);
    let count = word::low(line.w, k.lo);
    if !k.is_exact() || count >= 64 || k.lo != count * lanes::units(line.w) {
        return None;
    }
    if !lanes::has(&w.t.lanes, op, line.w) {
        return None;
    }
    let rhs = imm(count);
    Some(Line { op, rhs, ..line })
}

/// What a shift by `count` of lanes of the width shifts, if such a line wrote the word.
fn unshifted(w: &Walk, op: VectorOp, width: Width, word: Operand, count: Operand) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) word }
    ensures { Unshifted w.now op width word count result }
{
    let line = defined(w, word)?;
    if lanes::same(line.op, LaneOp::Vector { op }) && line.w == width && same(line.rhs, count) {
        Some(line.lhs)
    } else {
        None
    }
}

/// A shift right drops the low bits, so what cleared them before it is not needed. A count of the
/// lane's width or more clears the sign too, so the count must be below it.
pub fn past_cleared(w: &Walk, line: Line) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameIf w.now line result }
{
    if !lanes::same(line.op, LaneOp::Vector { op: VectorOp::Sar }) {
        return None;
    }
    let Operand::Imm { bits } = line.rhs else {
        return None;
    };
    if bits >= word::bits(line.w) as u64 {
        return None;
    }
    let lowered = unshifted(w, VectorOp::Shl, line.w, line.lhs, line.rhs)?;
    let lhs = unshifted(w, VectorOp::Shr, line.w, lowered, line.rhs)?;
    Some(Line { lhs, ..line })
}

/// Whether the line shifts left by a count in each lane with no one instruction for it: an `Each`
/// `Shl`, or a `ShlBy` at 16 bits.
fn shifts_left(line: Line) -> bool
    ensures { T result → ShiftsLeft line.op }
{
    if lanes::same(line.op, LaneOp::Each { op: BinOp::Shl }) {
        return true;
    }
    let by_lane = LaneOp::Vector {
        op: VectorOp::ShlBy,
    };
    lanes::same(line.op, by_lane) && line.w == Width::W16
}

/// The word with 2 to the power of each count, for a shift left by counts that differ, where a
/// product of such lanes is one instruction and the shift is not.
pub fn as_powers(w: &Walk, dst: Reg, line: Line) -> Option<u64>
    requires { WalkOk w.now × Live (out_of w.now) line.rhs }
    ensures { PowersOf (values_of w.now) line result }
{
    if !shifts_left(line) {
        return None;
    }
    let k = w.t.values.known_of(line.rhs);
    let is_one = k.lo == word::low(line.w, k.lo) * lanes::units(line.w);
    if !k.is_exact()
        || (is_one && beside::counts_alike(w, dst, line))
        || !lanes::has(&w.t.lanes, LaneOp::Each { op: BinOp::Mul }, line.w)
    {
        return None;
    }
    let bits = word::bits(line.w);
    let mut powers = 0;
    for i in 0..8 / word::bytes(line.w) {
        let count = word::low(line.w, k.lo >> (i * bits));
        if count >= bits as u64 {
            return None;
        }
        powers |= 1 << count << (i * bits);
    }
    Some(powers)
}
