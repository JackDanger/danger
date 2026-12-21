// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Casts, negations and fused products, which the table numbers.
//! A cast of a float to an integer drops the fraction and takes -0.0 to 0. So it need not wait for
//! the `trunc` or the sum with 0.0 that MIR asks for before it.

ghost { from Rattle.mid.types use Inst, Operand, Reg-Type as Reg };
ghost { from Rattle.simplify.specs.Variants use a_expr_changed, a_expr_divided, a_expr_fused };
ghost { from Rattle.simplify.specs.Walk.Between use Computed };
ghost { from Rattle.simplify.specs.Walk.Known use Ordered, k_of };
ghost { from Rattle.simplify.specs.Walk.Reading use CastsAlike, FloatKnown };
ghost { from Rattle.simplify.specs.Walk.Table use inst_of };
ghost {
  from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_, WalkOk, no_reg, out_of
};

use crate::values::known;
use crate::values::known::Known;
use crate::walk::format_known;
use crate::walk::state::{Dest, Walk};
use crate::walk::tables::value_table::{Change, Expr};
use crate::walk::tables::values::{Values, def};
use machine::{Float, FloatUn, Size};
use mid::{FloatOp, Func, Inst, Operand, Reg};
use mid_func::operand::reg;

/// The float to which 0.0 was added to make `x`, else `x`.
fn before_zero(out: &Func, v: &Values, f: Float, x: Reg) -> Reg
    requires { Readable_ out.now v.now × Live out.now (Operand.Reg x) }
    ensures { CastsAlike out.now v.now f x result }
{
    let Inst::FloatBin {
        op: FloatOp::Add,
        f: own,
        lhs,
        rhs,
        ..
    } = def(out, v, reg(x))
    else {
        return x;
    };
    let added = v.known_of(reg(rhs));
    if own == f && added.is_exact() && added.lo == 0 {
        lhs
    } else {
        x
    }
}

/// The float whose fraction was dropped to make `x`, else `x`.
fn before_trunc(out: &Func, v: &Values, f: Float, x: Reg) -> Reg
    requires { Readable_ out.now v.now × Live out.now (Operand.Reg x) }
    ensures { CastsAlike out.now v.now f x result }
{
    match def(out, v, reg(x)) {
        Inst::FloatBin {
            op: FloatOp::Of { op: FloatUn::Trunc },
            f: own,
            rhs,
            ..
        } if own == f => rhs,
        _ => x,
    }
}

pub fn to_int(w: &mut Walk, f: Float, s: Size, dst: Reg, from: Reg) -> Operand
    requires {
        WalkOk w.old × (dst.id < (out_of w.old).nregs) × Live (out_of w.old) (Operand.Reg from)
    }
    ensures {
        WalkOk w.new × ((d : Reg) → Computed w.old w.new dst (Inst.FloatToInt f s d from) result)
    }
{
    let whole = before_zero(w.out, &w.t.values, f, from);
    let src = before_trunc(w.out, &w.t.values, f, whole);
    changed(w, dst, Change::ToInt { f, s }, src)
}

fn known_after(by: Change) -> Known
    ensures {
        Ordered (k_of result)
        × ((src : Reg) → FloatKnown (inst_of (a_expr_changed by src) no_reg) result)
    }
{
    match by {
        Change::ToFloat { f, .. } => format_known(f),
        Change::ToInt { .. } => known::ANY,
        Change::ToFormat { to } => format_known(to),
        Change::Negate { f } => format_known(f),
    }
}

pub fn changed(w: &mut Walk, dst: Reg, by: Change, src: Reg) -> Operand
    requires {
        WalkOk w.old × (dst.id < (out_of w.old).nregs) × Live (out_of w.old) (Operand.Reg src)
    }
    ensures {
        WalkOk w.new
        × ((d : Reg) → Computed w.old w.new dst (inst_of (a_expr_changed by src) d) result)
    }
{
    let k = known_after(by);
    w.value(Dest::Reg { reg: dst }, Expr::Changed { by, src }, k)
}

pub fn fused(w: &mut Walk, dst: Reg, f: Float, a: Reg, b: Reg, c: Reg) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) (Operand.Reg a)
        × Live (out_of w.old) (Operand.Reg b)
        × Live (out_of w.old) (Operand.Reg c)
    }
    ensures {
        WalkOk w.new
        × ((d : Reg) → Computed w.old w.new dst (inst_of (a_expr_fused f a b c) d) result)
    }
{
    w.value(
        Dest::Reg { reg: dst },
        Expr::Fused { f, a, b, c },
        known::ANY,
    )
}

/// Two words divided by one. The line stays, and is shared.
pub fn divided(w: &mut Walk, dst: Reg, rest: bool, a: Reg, b: Reg, c: Reg) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) (Operand.Reg a)
        × Live (out_of w.old) (Operand.Reg b)
        × Live (out_of w.old) (Operand.Reg c)
    }
    ensures {
        WalkOk w.new
        × ((d : Reg) → Computed w.old w.new dst (inst_of (a_expr_divided rest a b c) d) result)
    }
{
    let expr = Expr::Divided {
        rest,
        high: a,
        low: b,
        by: c,
    };
    w.value(Dest::Reg { reg: dst }, expr, known::ANY)
}
