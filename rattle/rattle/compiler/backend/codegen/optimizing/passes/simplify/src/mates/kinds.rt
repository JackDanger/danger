// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Kinds of operations on lanes, by how their lines go together, and which registers are floats.

use ids::Class;
use mid::{Func, LaneOp, REGS, Reg, VectorOp};
use mid_func::lanes;

pub fn is_float(f: &Func, r: Reg) -> bool {
    (r.id as usize) < REGS && f.classes[r.id as usize] == Class::Float
}

/// Whether the second operand is one count for all lanes.
pub fn counts_once(op: LaneOp) -> bool {
    is_vector(op, VectorOp::Shl) || is_vector(op, VectorOp::Shr) || is_vector(op, VectorOp::Sar)
}

pub fn packs(op: LaneOp) -> bool {
    match op {
        LaneOp::Vector { op } => {
            op == VectorOp::Pack
                || op == VectorOp::PackSigned
                || op == VectorOp::Narrow
                || op == VectorOp::NarrowFloats
                || op == VectorOp::DoublesToInts
                || op == VectorOp::Tops
        }
        LaneOp::Pick { .. } => true,
        _ => false,
    }
}

pub fn is_vector(op: LaneOp, of: VectorOp) -> bool {
    lanes::same(op, LaneOp::Vector { op: of })
}

/// For an operation on the low halves of both words, the same on their high halves.
pub fn on_high_halves(op: LaneOp) -> Option<VectorOp> {
    let LaneOp::Vector { op } = op else {
        return None;
    };
    match op {
        VectorOp::ZipLow => Some(VectorOp::ZipHigh),
        VectorOp::MulLongLow => Some(VectorOp::MulLongHigh),
        _ => None,
    }
}
