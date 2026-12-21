// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rotates written as a pair of shifts, found from what each side reads.

ghost { from Rattle.simplify.specs.Walk.Reading use IsRest, ReadsAlike, Rotated };
ghost { from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_ };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::arith::Rotation;
use crate::walk::tables::values::{Values, def, resolved};
use machine::Size;
use mid::{BinOp, Func, Inst, Operand};
use mid_func::operand::{imm, same};
use support::word;

/// Recognizes an or of two shifts that is a rotation.
pub fn rotation_of(out: &Func, v: &Values, s: Size, left: Operand, right: Operand) -> Rotation
    requires { Readable_ out.now v.now × Live out.now left × Live out.now right }
    ensures { Rotated out.now v.now s left right result }
{
    match fixed_rotation(out, v, s, left, right) {
        Rotation::Of { src, count } => Rotation::Of { src, count },
        Rotation::None => varying_rotation(out, v, s, left, right),
    }
}

/// Looks through a mask that keeps the bits of a count which a shift reads.
pub fn unmasked(out: &Func, v: &Values, s: Size, count: Operand) -> Operand
    requires { Readable_ out.now v.now × Live out.now count }
    ensures { Live out.now result × ReadsAlike out.now v.now s count result }
{
    let read = word::bits(word::width_of(s)) as u64 - 1;
    match def(out, v, count) {
        Inst::Bin {
            op: BinOp::And,
            lhs,
            rhs: Operand::Imm { bits },
            ..
        } if bits & read == read => lhs,
        _ => count,
    }
}

/// Whether `rest` as a shift's count is the number of bits less `count`.
fn is_rest(out: &Func, v: &Values, s: Size, rest: Operand, count: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now rest × Live out.now count }
    ensures { T result → IsRest out.now v.now s rest count }
{
    let bits = word::bits(word::width_of(s)) as u64;
    let count = unmasked(out, v, s, count);
    match def(out, v, unmasked(out, v, s, rest)) {
        Inst::Bin {
            op: BinOp::Sub,
            lhs,
            rhs,
            ..
        } => same(resolved(out, v, lhs), imm(bits)) && same(unmasked(out, v, s, rhs), count),
        _ => false,
    }
}

/// Recognizes `(x << m) | (x >> n)` where one count is the number of bits less the other.
fn varying_rotation(out: &Func, v: &Values, s: Size, left: Operand, right: Operand) -> Rotation
    requires { Readable_ out.now v.now × Live out.now left × Live out.now right }
    ensures { Rotated out.now v.now s left right result }
{
    let Inst::Bin {
        op: BinOp::Shl,
        s: s1,
        lhs: src,
        rhs: up,
        ..
    } = def(out, v, left)
    else {
        return Rotation::None;
    };
    if let Inst::Bin {
        op: BinOp::Shr,
        s: s2,
        lhs,
        rhs: down,
        ..
    } = def(out, v, right)
    {
        let opposite = is_rest(out, v, s, up, down) || is_rest(out, v, s, down, up);
        if s1 == s && s2 == s && same(lhs, src) && opposite {
            return Rotation::Of { src, count: up };
        }
    }
    Rotation::None
}

/// Recognizes `(x << k) | (x >> (bits - k))` for a constant k.
fn fixed_rotation(out: &Func, v: &Values, s: Size, left: Operand, right: Operand) -> Rotation
    requires { Readable_ out.now v.now × Live out.now left × Live out.now right }
    ensures { Rotated out.now v.now s left right result }
{
    let Inst::Bin {
        op: BinOp::Shl,
        s: s1,
        lhs: src,
        rhs: Operand::Imm { bits: k },
        ..
    } = def(out, v, left)
    else {
        return Rotation::None;
    };
    if let Inst::Bin {
        op: BinOp::Shr,
        s: s2,
        lhs,
        rhs,
        ..
    } = def(out, v, right)
    {
        let bits = word::bits(word::width_of(s)) as u64;
        let sizes = s1 == s && s2 == s && k > 0 && k < bits;
        if sizes && same(lhs, src) && same(rhs, imm(bits - k)) {
            return Rotation::Of { src, count: imm(k) };
        }
    }
    Rotation::None
}
