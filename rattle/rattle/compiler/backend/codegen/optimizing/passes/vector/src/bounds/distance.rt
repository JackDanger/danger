// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A select that gives the distance between two numbers, as `abs_diff` does.

ghost { from Rattle.vector.specs.Lanes.Distance use Between, Differs };
ghost { from Rattle.vector.specs.View use InTable };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::turn::Turn;
use mid::{BinOp, Cond, Func, Inst, Operand, Test};
use mid_func::operand::same;

#[derive(Clone, Copy)]
pub struct Two {
    pub x: Operand,
    pub y: Operand,
}

/// Whether `a` is `x - y`.
fn is_difference(f: &Func, t: &Turn, a: Operand, x: Operand, y: Operand) -> bool
    requires { InTable f.now t.now }
    ensures { T result → Differs f.now t.now a x y }
{
    let Operand::Reg { reg } = t.origin(f, a) else {
        return false;
    };
    let Some(row) = t.writer(f, reg) else {
        return false;
    };
    let Inst::Bin {
        op: BinOp::Sub,
        lhs,
        rhs,
        ..
    } = t.row(f, row)
    else {
        return false;
    };
    same(lhs, x) && same(rhs, y)
}

fn are_differences(f: &Func, t: &Turn, yes: Operand, no: Operand, x: Operand, y: Operand) -> bool
    requires { InTable f.now t.now }
    ensures { T result → Differs f.now t.now yes x y × Differs f.now t.now no y x }
{
    is_difference(f, t, yes, x, y) && is_difference(f, t, no, y, x)
}

/// The two numbers whose distance the select gives, if both fit the test and 32 bits. The
/// caller checks that.
pub fn between(f: &Func, t: &Turn, test: Test, yes: Operand, no: Operand) -> Option<Two>
    requires { InTable f.now t.now }
    ensures { Between f.now t.now test yes no result }
{
    let Test::Int { cond, lhs, rhs, .. } = test else {
        return None;
    };
    let found = match cond {
        Cond::Ult | Cond::Ule => are_differences(f, t, yes, no, rhs, lhs),
        Cond::Ugt | Cond::Uge => are_differences(f, t, yes, no, lhs, rhs),
        Cond::Eq | Cond::Ne | Cond::Slt | Cond::Sle | Cond::Sgt | Cond::Sge => false,
    };
    if found {
        Some(Two { x: lhs, y: rhs })
    } else {
        None
    }
}
