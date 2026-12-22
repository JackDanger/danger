// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What like lines on numbers come to on lanes.

use crate::sink::merged::facts::{LANES, lanes_of};
use crate::sink::merged::shares::{Lane, is_past, lane_of};
use machine::{Size, Width};
use mid::{Addr, BinOp, Inst, LaneOp, LaneSet, Operand, Reg, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, reg, same};
use support::word;

pub type Parts = [Operand; LANES];

pub const NO_PARTS: Parts = [Operand::Imm { bits: 0 }; LANES];

#[derive(Clone, Copy)]
pub enum Shape {
    Both { op: LaneOp, a: Parts, b: Parts },
    Count { op: VectorOp, a: Parts, by: u64 },
    Move { a: Parts },
    Load { addr: Addr },
    Halves { of: Reg },
    Other,
}

fn halves(low: Inst, high: Inst) -> Option<Reg> {
    match (low, high) {
        (
            Inst::Zext {
                from: Width::W32,
                src,
                ..
            },
            Inst::Bin {
                op: BinOp::Shr,
                s: Size::S64,
                lhs,
                rhs: Operand::Imm { bits: 32 },
                ..
            },
        ) if same(lhs, reg(src)) => Some(src),
        _ => None,
    }
}

fn is_turn(op: VectorOp) -> bool {
    matches!(op, VectorOp::Rol)
}

/// Adds the lane to what the earlier ones came to.
fn with_lane(shape: Shape, k: usize, lane: Lane, w: Width) -> Shape {
    let at = k % LANES;
    match (shape, lane) {
        (Shape::Both { op, mut a, mut b }, Lane::Both(other, x, y)) if lanes::same(op, other) => {
            a[at] = x;
            b[at] = y;
            Shape::Both { op, a, b }
        }
        (Shape::Count { op, mut a, by }, Lane::Count(other, x, count))
            if by == count && lanes::same(LaneOp::Vector { op }, LaneOp::Vector { op: other }) => {
            a[at] = x;
            Shape::Count { op, a, by }
        }
        (Shape::Move { mut a }, Lane::Move(x)) => {
            a[at] = x;
            Shape::Move { a }
        }
        (Shape::Load { addr }, Lane::Load(next))
            if is_past(addr, next, at as u64 * word::bytes(w) as u64) => { shape }
        _ => Shape::Other,
    }
}

pub fn shape_of(lines: &[Inst; LANES], w: Width, set: &LaneSet) -> Shape {
    if w == Width::W32
        && let Some(of) = halves(lines[0], lines[1])
    {
        return Shape::Halves { of };
    }
    let mut shape = match lane_of(lines[0], w) {
        Lane::Both(op, ..) if lanes::has(set, op, w) => Shape::Both {
            op,
            a: NO_PARTS,
            b: NO_PARTS,
        },
        Lane::Count(op, _, by) if is_turn(op) || lanes::has(set, LaneOp::Vector { op }, w) => {
            Shape::Count {
                op,
                a: NO_PARTS,
                by,
            }
        }
        Lane::Move(_) => Shape::Move { a: NO_PARTS },
        Lane::Load(addr) => Shape::Load { addr },
        _ => return Shape::Other,
    };
    for k in 0..lanes_of(w) {
        shape = with_lane(shape, k, lane_of(lines[k % LANES], w), w);
    }
    shape
}

/// The word whose lanes are the numbers, if all parts are numbers.
pub fn number_of(parts: &Parts, w: Width) -> Option<Operand> {
    let mut all = 0u64;
    for k in 0..lanes_of(w) {
        let Operand::Imm { bits } = parts[k % LANES] else {
            return None;
        };
        all |= word::low(w, bits).wrapping_shl((k as u32).wrapping_mul(word::bits(w)));
    }
    Some(imm(all))
}

/// Whether the parts are one register.
pub fn is_one(parts: &Parts, w: Width) -> bool {
    parts
        .iter()
        .take(lanes_of(w))
        .all(|&part| same(part, parts[0]))
}
