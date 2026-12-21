// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operations on vectors of floats, with scalars beside them.

use crate::harness::{Group, Subject};
use crate::writer::WORD;
use mir::BinaryOp::*;
use mir::Mode::Strict;
use mir::Operand::Constant;
use mir::{Format, IntTy, Operand, Rvalue, Ty, UnaryOp, VectorOp};

const SMALL: Ty = Ty::Int(IntTy::U16);

pub fn beside(group: &mut Group, format: Format) {
    match format {
        Format::Binary32 => add_all(group, Ty::Float(format), IntTy::I32, 4),
        Format::Binary64 => add_all(group, Ty::Float(format), IntTy::I64, 2),
    }
}

/// Two vectors and a scalar above zero, all of whole numbers.
fn operands(ty: Ty, count: u32) -> (Subject, [Operand; 3]) {
    let mut s = Subject::new();
    let simd = s.w.simd(ty, count);
    let mut made = [Constant(WORD, 0); 3];
    for side in 0..2 {
        let raw = s.w.load_lanes(s.data, 32 * side as u64, SMALL, count);
        let cast = Rvalue::RoundingCast(Strict, SMALL, ty, raw);
        made[side] = s.w.vector(simd, VectorOp::EachLane(cast));
    }
    let low = s.w.truncated(SMALL, s.word);
    let odd = s.w.binary(BitOr, SMALL, low, Constant(SMALL, 1));
    made[2] =
        s.w.compute(ty, Rvalue::RoundingCast(Strict, SMALL, ty, odd));
    (s, made)
}

fn add(group: &mut Group, name: &str, mut s: Subject, ty: Ty, count: u32, op: VectorOp<'_>) {
    let simd = s.w.simd(ty, count);
    let value = s.w.vector(simd, op);
    s.w.store_lanes(s.data, 96, ty, count, value);
    group.add(&format!("{} {}", count, name), s, Constant(WORD, 0));
}

fn add_all(group: &mut Group, ty: Ty, mask: IntTy, count: u32) {
    for (left, right) in [(0, 1), (0, 2), (2, 1), (2, 2)] {
        for op in [Add(Strict), Sub(Strict), Mul(Strict)] {
            let (s, it) = operands(ty, count);
            let each = VectorOp::EachLane(Rvalue::Binary(op, ty, it[left], it[right]));
            add(group, &format!("{:?}", op), s, ty, count, each);
        }
        for op in [Eq, Ne, Lt, Le, Gt, Ge] {
            let (s, it) = operands(ty, count);
            let test = VectorOp::AllOnesIf(Rvalue::Binary(op, ty, it[left], it[right]));
            add(group, &format!("{:?}", op), s, Ty::Int(mask), count, test);
        }
    }
    for side in [0, 2] {
        let (s, it) = operands(ty, count);
        let each = VectorOp::EachLane(Rvalue::Binary(Div(Strict), ty, it[side], it[2]));
        add(group, "divide", s, ty, count, each);
        let (s, it) = operands(ty, count);
        let each = VectorOp::EachLane(Rvalue::Unary(UnaryOp::Sqrt(Strict), ty, it[side]));
        add(group, "root", s, ty, count, each);
        let (s, it) = operands(ty, count);
        add(
            group,
            "copy",
            s,
            ty,
            count,
            VectorOp::EachLane(Rvalue::Operand(it[side])),
        );
    }
}
