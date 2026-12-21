// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lines on lanes that give one of their operands back, since the other is all zeros or all ones.

ghost { from Rattle.simplify.specs.Walk.Told.Units use GivenBack, Sorts, side_of, side_of_each };
ghost { from Rattle.simplify.specs.Walk.Values use InTable };

use crate::values::known::Known;
use crate::walk::lanes::Line;
use crate::walk::tables::values::Values;
use mid::{BinOp, LaneOp, Operand, VectorOp};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Bits {
    Zeros,
    Ones,
    Mixed,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Side {
    Lhs,
    Rhs,
    Neither,
}

fn bits_of(k: Known) -> Bits
    ensures { Sorts k result }
{
    if k.hi == 0 {
        Bits::Zeros
    } else if k.lo == u64::MAX {
        Bits::Ones
    } else {
        Bits::Mixed
    }
}

fn side_of_each(op: BinOp, lhs: Bits, rhs: Bits) -> Side
    ensures { result ≡ side_of_each op lhs rhs }
{
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Or | BinOp::Xor if rhs == Bits::Zeros => Side::Lhs,
        BinOp::Add | BinOp::Or | BinOp::Xor if lhs == Bits::Zeros => Side::Rhs,
        BinOp::And if lhs == Bits::Zeros || rhs == Bits::Ones => Side::Lhs,
        BinOp::And if lhs == Bits::Ones || rhs == Bits::Zeros => Side::Rhs,
        _ => Side::Neither,
    }
}

fn side_of(op: LaneOp, lhs: Bits, rhs: Bits) -> Side
    ensures { result ≡ side_of op lhs rhs }
{
    match op {
        LaneOp::Each { op } => side_of_each(op, lhs, rhs),
        LaneOp::Pick { low: 0, high: 1 } => Side::Lhs,
        LaneOp::Pick { low: 2, high: 3 } => Side::Rhs,
        LaneOp::Vector {
            op: VectorOp::Shl | VectorOp::Shr | VectorOp::Sar,
        } if rhs == Bits::Zeros => Side::Lhs,
        LaneOp::Vector { op } if op == VectorOp::AndNot => {
            if lhs == Bits::Zeros || rhs == Bits::Zeros {
                Side::Rhs
            } else {
                Side::Neither
            }
        }
        _ => Side::Neither,
    }
}

pub fn given_back(v: &Values, line: Line) -> Option<Operand>
    requires { InTable line.lhs × InTable line.rhs }
    ensures { GivenBack v.now line result }
{
    let lhs = bits_of(v.known_of(line.lhs));
    let rhs = bits_of(v.known_of(line.rhs));
    match side_of(line.op, lhs, rhs) {
        Side::Lhs => Some(line.lhs),
        Side::Rhs => Some(line.rhs),
        Side::Neither => None,
    }
}
