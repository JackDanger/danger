// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The remainder of two words divided by one.

ghost { from Rattle.machine.types use Size };
ghost { from Rattle.mid.types use BinOp, Operand };
ghost { from Rattle.simplify.specs.Rules.Limbing use LimbRule, Quotient, Rest as Rest_ };
ghost { from Rattle.simplify.specs.Walk.Told use Aimed, Live, WalkOk, out_of, values_of };

use crate::values::known;
use crate::walk::state::{Dest, Walk};
use crate::walk::tables::value_table::Expr;
use crate::walk::tables::values::def;
use machine::Size;
use mid::{BinOp, Inst, Operand, Reg, ThreeOp};
use mid_func::operand::{reg, same};

#[derive(Clone, Copy)]
struct Division {
    high: Reg,
    low: Reg,
    by: Reg,
}

/// The division that made `quotient`, if a product alone reads its result.
fn division(w: &Walk, quotient: Operand, low: Operand, by: Operand) -> Option<Division>
    requires { WalkOk w.now × Live (out_of w.now) quotient }
    ensures { Quotient (out_of w.now) (values_of w.now) quotient low by result }
{
    let Inst::Three {
        op: ThreeOp::Divide { rest: false },
        dst,
        a,
        b,
        c,
    } = def(w.out, &w.t.values, quotient)
    else {
        return None;
    };
    if w.t.places.is_only_multiplied(dst) & same(reg(b), low) & same(reg(c), by) {
        Some(Division {
            high: a,
            low: b,
            by: c,
        })
    } else {
        None
    }
}

fn rest(w: &mut Walk, dest: Dest, of: Division) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) (Operand.Reg of.high)
        × Live (out_of w.old) (Operand.Reg of.low)
        × Live (out_of w.old) (Operand.Reg of.by)
    }
    ensures { Rest_ w.old w.new dest of result }
{
    let Division { high, low, by } = of;
    let expr = Expr::Divided {
        rest: true,
        high,
        low,
        by,
    };
    w.value(dest, expr, known::ANY)
}

/// `low - quotient * by`, which the division gives in place of the quotient.
pub fn rule(w: &mut Walk, dest: Dest, low: Operand, product: Operand) -> Option<Operand>
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) low
        × Live (out_of w.old) product
    }
    ensures { LimbRule w.old w.new dest Size.S64 BinOp.Sub low product result }
{
    let Inst::Bin {
        op: BinOp::Mul,
        s: Size::S64,
        lhs,
        rhs,
        ..
    } = def(w.out, &w.t.values, product)
    else {
        return None;
    };
    if let Some(of) = division(w, lhs, low, rhs) {
        return Some(rest(w, dest, of));
    }
    let of = division(w, rhs, low, lhs)?;
    Some(rest(w, dest, of))
}
