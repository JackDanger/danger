// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A field of bits that is brought down, masked and raised again moves by one shift.

ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from Rattle.simplify.specs.Walk.Told.Fields use CountOf, FieldOf, Moved as Moved_ };
ghost { from Rattle.simplify.specs.Walk.Told.Sides use Divided as Divided_, SidesLive };

use crate::walk::lanes::choosing::masks::{AND, defined};
use crate::walk::lanes::divided::each_lane;
use crate::walk::lanes::sides::{Sides, number, shift, step, with_mate};
use crate::walk::lanes::{Line, beside};
use crate::walk::state::{Stage, Walk};
use machine::Width;
use mid::{LaneOp, Operand, Reg, VectorOp};
use mid_func::lanes;
use support::word;

/// `((x >> down) & mask) << up` in each lane.
#[derive(Clone, Copy)]
struct Field {
    x: Operand,
    down: u64,
    mask: u64,
    up: u64,
}

fn count(op: VectorOp, width: Width, line: Line) -> Option<u64>
    ensures { CountOf op width line result }
{
    let Operand::Imm { bits } = line.rhs else {
        return None;
    };
    let is_shift = lanes::same(line.op, LaneOp::Vector { op }) && line.w == width;
    if is_shift && bits < word::bits(width) as u64 {
        Some(bits)
    } else {
        None
    }
}

fn field_of(w: &Walk, line: Line) -> Option<Field>
    requires { WalkOk w.now × Live (out_of w.now) line.lhs }
    ensures { FieldOf w.now line result }
{
    let up = count(VectorOp::Shl, line.w, line)?;
    let masked = defined(w, line.lhs)?;
    if !lanes::same(masked.op, AND) {
        return None;
    }
    let mask = each_lane(w, line.w, masked.rhs)?;
    let lowered = defined(w, masked.lhs)?;
    let down = count(VectorOp::Shr, line.w, lowered)?;
    Some(Field {
        x: lowered.lhs,
        down,
        mask,
        up,
    })
}

/// What the field of the other word reads, or `found.x` where there is no other word. None where
/// the line on the other word is no such field.
fn mate_of(w: &Walk, dst: Reg, found: Field) -> Option<Operand>
    requires { WalkOk w.now }
{
    let Some(other) = beside::mate(w, dst) else {
        return Some(found.x);
    };
    let next = field_of(w, other)?;
    if next.down == found.down && next.up == found.up && next.mask == found.mask {
        Some(next.x)
    } else {
        None
    }
}

/// Each lane shifted to where the field ends.
fn moved(w: &mut Walk, width: Width, x: Sides, found: Field) -> Sides
    requires { WalkOk w.old × SidesLive w.old x × (found.down < 2 ^ 32) × (found.up < 2 ^ 32) }
    ensures { Moved_ w.old w.new width x found result }
{
    if found.down <= found.up {
        shift(w, VectorOp::Shl, width, x, (found.up - found.down) as u32)
    } else {
        shift(w, VectorOp::Shr, width, x, (found.down - found.up) as u32)
    }
}

pub fn moved_once(w: &mut Walk, dst: Reg, line: Line) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) line.lhs
        × Live (out_of w.old) line.rhs
    }
    ensures { Divided_ w.old w.new dst line result }
{
    if w.stage == Stage::Early {
        return None;
    }
    let found = field_of(w, line)?;
    let mate = mate_of(w, dst, found)?;
    let x = with_mate(w, found.x, mate);
    let placed = moved(w, line.w, x, found);
    let kept = word::low(line.w, found.mask << found.up);
    let mask = number(w, word::mul(kept, lanes::units(line.w)));
    Some(step(w, AND, line.w, placed, mask).own)
}
