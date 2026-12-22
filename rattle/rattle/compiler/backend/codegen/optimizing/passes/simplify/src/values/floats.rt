// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Arithmetic on known floats. Finite operands give no NaN, but for a quotient by 0, so every
//! processor gives the same bits.

ghost { from Rattle.machine.types use Float };
ghost { from Rattle.simplify.specs.Walk.Folding use Folded, FoldedLow };

use machine::{Float, Width};
use mid::FloatOp;
use support::word;

/// A processor may be set to read such a float as 0, and no answer is to depend on that.
pub fn is_subnormal(f: Float, word: u64) -> bool {
    match f {
        Float::F32 => word & 0x7F80_0000 == 0 && word & 0x7F_FFFF != 0,
        Float::F64 => word & 0x7FF0_0000_0000_0000 == 0 && word & 0xF_FFFF_FFFF_FFFF != 0,
    }
}

fn singles(op: FloatOp, a: u32, b: u32) -> Option<u32>
    ensures { Folded op Float.F32 a b result }
{
    let (x, y) = (f32::from_bits(a), f32::from_bits(b));
    if !x.is_finite() {
        return None;
    }
    if !y.is_finite() {
        return None;
    }
    match op {
        FloatOp::Add => Some((x + y).to_bits()),
        FloatOp::Sub => Some((x - y).to_bits()),
        FloatOp::Mul => Some((x * y).to_bits()),
        FloatOp::Div if y != 0.0 => Some((x / y).to_bits()),
        _ => None,
    }
}

fn doubles(op: FloatOp, a: u64, b: u64) -> Option<u64>
    ensures { Folded op Float.F64 a b result }
{
    let (x, y) = (f64::from_bits(a), f64::from_bits(b));
    if !x.is_finite() {
        return None;
    }
    if !y.is_finite() {
        return None;
    }
    match op {
        FloatOp::Add => Some((x + y).to_bits()),
        FloatOp::Sub => Some((x - y).to_bits()),
        FloatOp::Mul => Some((x * y).to_bits()),
        FloatOp::Div if y != 0.0 => Some((x / y).to_bits()),
        _ => None,
    }
}

fn of_low_bits(op: FloatOp, f: Float, lhs: u64, rhs: u64) -> Option<u64>
    ensures { FoldedLow op f lhs rhs result }
{
    match f {
        Float::F32 => {
            let (a, b) = (word::low(Width::W32, lhs), word::low(Width::W32, rhs));
            let bits = singles(op, a as u32, b as u32)?;
            Some(bits as u64)
        }
        Float::F64 => doubles(op, lhs, rhs),
    }
}

/// The bits of `lhs op rhs`.
pub fn fold(op: FloatOp, f: Float, lhs: u64, rhs: u64) -> Option<u64>
    ensures { FoldedLow op f lhs rhs result }
{
    if is_subnormal(f, lhs) || is_subnormal(f, rhs) {
        return None;
    }
    let bits = of_low_bits(op, f, lhs, rhs)?;
    if is_subnormal(f, bits) {
        return None;
    }
    Some(bits)
}
