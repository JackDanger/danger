// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The two spellings of an operation on vector registers: without VEX and under it.

ghost { from Rattle.parts.specs.Coding use is_plain, plain_parts, second_of, under_vex, vex_parts };

use crate::lanes::missing;
use parts::{Operands, Parts};
use x64::{Op, Whole, Xm};
use x64_support::is_unary;

/// Whether the operation needs no third register, and no memory that may be unaligned.
pub fn is_plain(op: &Op) -> bool
    ensures { result ≡ is_plain op.now }
{
    match *op {
        Op::Vector {
            by: Whole::ShiftBy { .. } | Whole::Spread { .. },
            ..
        } => false,
        Op::FloatArith { dst, first, .. }
        | Op::IntToFloat { dst, first, .. }
        | Op::FloatToFloat { dst, first, .. }
        | Op::Vector {
            dst,
            first,
            src: Xm::Xmm { .. },
            ..
        } => dst.n == first.n,
        Op::Vector { .. } | Op::Fma { .. } | Op::MixLanes { .. } => false,
        Op::ShiftLanes { dst, src, .. } => dst.n == src.n,
        _ => true,
    }
}

pub fn plain(op: Op, parts: Parts) -> Parts
    ensures { result ≡ plain_parts op parts }
{
    if is_plain(&op) { parts } else { missing() }
}

/// The register that VEX names, if it spells the operation.
fn second(op: Op) -> Option<u32>
    ensures { result ≡ second_of op }
{
    match op {
        Op::Vector { by, dst, first, .. } if is_unary(by) => {
            if dst.n == first.n { Some(0) } else { None }
        }
        Op::FloatArith { first, .. }
        | Op::Fma { first, .. }
        | Op::MixLanes { first, .. }
        | Op::IntToFloat { first, .. }
        | Op::FloatToFloat { first, .. }
        | Op::Vector { first, .. } => Some(first.n),
        Op::ShiftLanes { dst, .. } => Some(dst.n),
        _ => if x64_support::is_vector(op) {
            Some(0)
        } else {
            None
        },
    }
}

/// The maps 0F, 0F 38 and 0F 3A are 1, 2 and 3.
fn under_vex(opcode: u16) -> u16
    ensures { result ≡ under_vex opcode }
{
    let byte = opcode & 0xFF;
    if opcode < 0x3800 {
        0xC100 + byte
    } else if opcode < 0x3A00 {
        0xC200 + byte
    } else {
        0xC300 + byte
    }
}

pub fn vex(op: Op, long: bool, parts: Parts) -> Parts
    ensures { result ≡ vex_parts op long parts }
{
    if let Operands::ModRm { reg, rm } = parts.operands {
        if let Some(second) = second(op) {
            return Parts {
                opcode: under_vex(parts.opcode),
                operands: Operands::Vex {
                    reg,
                    second,
                    long,
                    rm,
                },
                ..parts
            };
        }
    }
    missing()
}
