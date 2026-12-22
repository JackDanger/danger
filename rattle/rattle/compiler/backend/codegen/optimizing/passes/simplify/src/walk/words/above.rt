// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A right shift drops the low bits of a word, and with them an operand of an `Xor` or an `Or` that
//! has only those bits. In a checksum by tables the upper bytes of the input then do not wait for
//! the sum. An extension drops the high bits, and with them an operand of an `Or` that has only
//! those.

ghost { from Rattle.simplify.specs.Rules.Above use Below as Below_, Kept as Kept_, ShiftedAlike };
ghost { from Rattle.simplify.specs.Walk.Reading use Unextended };
ghost {
  from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_, WalkOk, out_of, values_of
};
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::state::{Stage, Walk};
use crate::walk::tables::values::{Values, def};
use crate::walk::words::shifts::joined;
use machine::{Size, Width};
use mid::{BinOp, Func, Inst, Operand};
use mid_func::operand::{is_imm, same};
use support::word;

fn is_below(out: &Func, v: &Values, a: Operand, count: u64) -> bool
    requires { Readable_ out.now v.now × Live out.now a × (count < 64) }
    ensures { T result → Below_ v.now count a }
{
    v.known_of(a).hi < 1u64 << count
}

/// Whether `a` is a left shift that a right shift by `count` cannot take back. Such a shift goes
/// into the operation that reads it, or into `halves`, if nothing else reads it.
fn is_raised(out: &Func, v: &Values, a: Operand, count: u64) -> bool
    requires { Readable_ out.now v.now × Live out.now a × (count < 64) }
{
    match def(out, v, a) {
        Inst::Bin { op, .. } if op == BinOp::Shl => {
            same(joined(out, v, BinOp::Shr, Size::S64, a, count).of, a)
        }
        _ => false,
    }
}

/// The register that has bits from `count` up, if the other side has none, and else `a`.
fn kept(out: &Func, v: &Values, a: Operand, lhs: Operand, rhs: Operand, count: u64) -> Operand
    requires { Readable_ out.now v.now × Live out.now lhs × Live out.now rhs × (count < 64) }
    ensures { Kept_ v.now count a lhs rhs result }
{
    if !is_raised(out, v, lhs, count) && is_below(out, v, rhs, count) {
        lhs
    } else if !is_imm(rhs) && !is_raised(out, v, rhs, count) && is_below(out, v, lhs, count) {
        rhs
    } else {
        a
    }
}

/// The word under a mask that keeps its low bits, and else `a`.
fn unmasked(out: &Func, v: &Values, from: Width, a: Operand) -> Operand
    requires { Readable_ out.now v.now × Live out.now a }
    ensures { Unextended out.now v.now from a result }
{
    let Inst::Bin {
        op: BinOp::And,
        lhs,
        rhs: Operand::Imm { bits },
        ..
    } = def(out, v, a)
    else {
        return a;
    };
    if from != Width::W64 && word::low(from, bits) == word::mask(from) {
        lhs
    } else {
        a
    }
}

/// The side of an `Or` that has all of its low bits, if the other has none, and else `a` with no
/// mask. So the tag of an enum is read from a word that was put together from its parts.
pub fn low_side(out: &Func, v: &Values, from: Width, a: Operand) -> Operand
    requires { Readable_ out.now v.now × Live out.now a }
    ensures { Unextended out.now v.now from a result }
{
    let Inst::Bin {
        op: BinOp::Or,
        s: Size::S64,
        lhs,
        rhs,
        ..
    } = def(out, v, a)
    else {
        return unmasked(out, v, from, a);
    };
    let mask = word::mask(from);
    if v.known_of(lhs).zeros & mask == mask {
        rhs
    } else if v.known_of(rhs).zeros & mask == mask {
        lhs
    } else {
        a
    }
}

/// What the operation may read in place of `a`. It waits for the last walk, since an earlier one
/// finds a rotation by two shifts of one word.
pub fn shifted(w: &Walk, op: BinOp, s: Size, a: Operand, count: u64) -> Operand
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { ShiftedAlike (out_of w.now) (values_of w.now) op s count a result }
{
    if w.stage == Stage::Early || count >= 64 {
        return a;
    }
    let BinOp::Shr = op else {
        return a;
    };
    let Size::S64 = s else {
        return a;
    };
    match def(w.out, &w.t.values, a) {
        Inst::Bin {
            op: BinOp::Xor,
            s: Size::S64,
            lhs,
            rhs,
            ..
        } => kept(w.out, &w.t.values, a, lhs, rhs, count),
        Inst::Bin {
            op: BinOp::Or,
            s: Size::S64,
            lhs,
            rhs,
            ..
        } => kept(w.out, &w.t.values, a, lhs, rhs, count),
        _ => a,
    }
}
