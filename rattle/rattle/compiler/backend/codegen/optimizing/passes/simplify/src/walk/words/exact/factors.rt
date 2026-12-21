// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The test that a product of numbers of 32 bits fits, read from the product on 32 bits that is
//! already made, so that one multiplication gives the result and the flag.

ghost { from Rattle.machine.types use Width };
ghost { from Rattle.simplify.specs.Rules.Exact use Overflows, SharesLow, Widens };
ghost { from Rattle.simplify.specs.Rules.Signed use Extends };
ghost { from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_ };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::deciding::conditions::unextended;
use crate::walk::tables::values::{Values, def};
use crate::walk::words::exact::Narrow;
use crate::walk::words::signed::extends;
use machine::{Size, Width};
use mid::{BinOp, Func, Inst, Operand};
use mid_func::operand::same;

/// The operand whose low half `x` extends. A number that is not negative extends its own.
fn extended(out: &Func, v: &Values, x: Operand) -> Option<Operand>
    requires { Readable_ out.now v.now × Live out.now x }
    ensures { Extends out.now v.now x result }
{
    if v.known_of(x).hi < 0x8000_0000 {
        return Some(x);
    }
    extends(out, v, x)
}

fn have_same_half(out: &Func, v: &Values, a: Operand, b: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now a × Live out.now b }
    ensures { T result → SharesLow out.now v.now Width.W32 a b }
{
    same(
        unextended(out, v, Width::W32, a),
        unextended(out, v, Width::W32, b),
    )
}

/// Whether `wide` is the low half of `narrow` with its sign extended.
fn widens(out: &Func, v: &Values, wide: Operand, narrow: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now wide × Live out.now narrow }
    ensures { T result → Widens out.now v.now wide narrow }
{
    match extended(out, v, wide) {
        Some(inner) => have_same_half(out, v, inner, narrow),
        None => false,
    }
}

/// The product whose result `kept` extends, where `whole` is the exact one.
pub fn overflowing(out: &Func, v: &Values, kept: Operand, whole: Operand) -> Option<Narrow>
    requires { Readable_ out.now v.now × Live out.now kept × Live out.now whole }
    ensures { IfSome result (Overflows out.now v.now kept whole) }
{
    let Some(low) = extends(out, v, kept) else {
        return None;
    };
    let Inst::Bin {
        op: BinOp::Mul,
        s: Size::S32,
        lhs,
        rhs,
        ..
    } = def(out, v, low)
    else {
        return None;
    };
    let Inst::Bin {
        op: BinOp::Mul,
        s: Size::S64,
        lhs: first,
        rhs: second,
        ..
    } = def(out, v, whole)
    else {
        return None;
    };
    let op = BinOp::Mul;
    if widens(out, v, first, lhs) && widens(out, v, second, rhs) {
        return Some(Narrow { op, lhs, rhs });
    }
    if widens(out, v, first, rhs) && widens(out, v, second, lhs) {
        return Some(Narrow { op, lhs, rhs });
    }
    None
}
