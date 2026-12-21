// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a select holds whose test orders the two words that a side subtracts.

ghost { from Rattle.simplify.specs.Rules.Sums use Bounds, InEither, InOrder, IsLow };
ghost { from Rattle.simplify.specs.Walk.Known use Ordered, k_of };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::values::known;
use crate::values::known::Known;
use crate::walk::state::Walk;
use crate::walk::tables::values::def;
use machine::Width;
use mid::{BinOp, Cond, Inst, Operand, Test};
use mid_func::operand::{reg, same};
use support::word;

/// Whether `a` holds the low `width` bits of `b`.
fn is_low(w: &Walk, a: Operand, width: Width, b: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { T result → IsLow w.now a width b }
{
    if same(a, b) {
        return w.t.values.known_of(a).fits(width);
    }
    let Inst::Zext { from, src, .. } = def(w.out, &w.t.values, a) else {
        return false;
    };
    if from != width {
        return false;
    }
    same(reg(src), b)
}

/// What `a` holds where `small` is no more than `large`, in their low `width` bits.
fn in_order(w: &Walk, a: Operand, width: Width, small: Operand, large: Operand) -> Known
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { InOrder w.now a width small large result × Ordered (k_of result) }
{
    let k = w.t.values.known_of(a);
    let Inst::Bin {
        op,
        s,
        lhs,
        rhs,
        ..
    } = def(w.out, &w.t.values, a)
    else {
        return k;
    };
    if op != BinOp::Sub {
        return k;
    }
    let from = w.t.values.known_of(lhs);
    if !from.fits(word::width_of(s)) {
        return k;
    }
    if !is_low(w, lhs, width, large) {
        return k;
    }
    if !is_low(w, rhs, width, small) {
        return k;
    }
    k.meet(known::range(0, from.hi))
}

/// What a select holds that gives `yes` only where `small` is no more than `large`, and `no` only
/// where it is no less.
fn in_either(
    w: &Walk,
    width: Width,
    small: Operand,
    large: Operand,
    yes: Operand,
    no: Operand,
) -> Known
    requires { WalkOk w.now × Live (out_of w.now) yes × Live (out_of w.now) no }
    ensures { InEither w.now width small large yes no result }
{
    let first = in_order(w, yes, width, small, large);
    first.join(in_order(w, no, width, large, small))
}

pub fn known_of(w: &Walk, test: Test, yes: Operand, no: Operand) -> Known
    requires { WalkOk w.now × Live (out_of w.now) yes × Live (out_of w.now) no }
    ensures { Bounds w.now test yes no result }
{
    if let Test::Int {
        cond,
        w: width,
        lhs,
        rhs,
    } = test
    {
        match cond {
            Cond::Ult => return in_either(w, width, lhs, rhs, yes, no),
            Cond::Ule => return in_either(w, width, lhs, rhs, yes, no),
            Cond::Ugt => return in_either(w, width, rhs, lhs, yes, no),
            Cond::Uge => return in_either(w, width, rhs, lhs, yes, no),
            _ => {}
        }
    }
    w.t.values.known_of(yes).join(w.t.values.known_of(no))
}
