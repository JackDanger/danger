// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A word that is below another is no further than it after one step.

ghost { from Rattle.mid.types use Test-Type as Test };
ghost { from Rattle.simplify.specs.Rules.Gaps use Asked, SaysOf };
ghost { from Rattle.simplify.specs.Rules.Steps use IsOrder, Moved as Moved_ };
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest };
ghost { from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_ };
ghost { from RattleLemmas.Options use IfSome };

use crate::values::known::Truth;
use crate::walk::arith::parts_of;
use crate::walk::deciding::conditions::recorded_int;
use crate::walk::state::Tables;
use crate::walk::tables::values::Values;
use ids::Label;
use machine::{Size, Width};
use mid::{Cond, Func, Operand, Test};
use mid_flow::dom::Dom;
use support::word;

/// The word to whose low bits `a` adds `by`.
fn before(out: &Func, v: &Values, w: Width, a: Operand, by: u64) -> Option<Operand>
    requires { Readable_ out.now v.now × Live out.now a }
    ensures { IfSome result (Moved_ out.now v.now w a by) }
{
    let wide = parts_of(out, v, Size::S64, a);
    if word::low(w, wide.by) == by {
        return Some(wide.from);
    }
    if let Width::W64 = w {
        return None;
    }
    let narrow = parts_of(out, v, Size::S32, a);
    if word::low(w, narrow.by) == by {
        Some(narrow.from)
    } else {
        None
    }
}

/// Decides `low < high`, where one of them took a step toward the other.
fn less(
    out: &Func,
    t: &Tables,
    dom: &Dom,
    at: Label,
    order: Cond,
    w: Width,
    low: Operand,
    high: Operand,
) -> Truth
    requires {
        Asked out.now t.now dom.now at × Live out.now low × Live out.now high × IsOrder order
    }
    ensures { SaysOf out.now t.now dom.now at (Test.Int order w low high) result }
{
    if let Some(x) = before(out, &t.values, w, high, 1) {
        if let Truth::Holds = recorded_int(&t.table, dom, at, order, w, x, low) {
            return Truth::Fails;
        }
    }
    if let Some(x) = before(out, &t.values, w, low, word::mask(w)) {
        if let Truth::Holds = recorded_int(&t.table, dom, at, order, w, high, x) {
            return Truth::Fails;
        }
    }
    Truth::Unknown
}

pub fn decide(out: &Func, t: &Tables, dom: &Dom, at: Label, test: Test) -> Truth
    requires { Asked out.now t.now dom.now at × LiveTest out.now test }
    ensures { SaysOf out.now t.now dom.now at test result }
{
    let Test::Int { cond, w, lhs, rhs } = test else {
        return Truth::Unknown;
    };
    match cond {
        Cond::Ult => less(out, t, dom, at, Cond::Ult, w, lhs, rhs),
        Cond::Uge => less(out, t, dom, at, Cond::Ult, w, lhs, rhs).opposite(),
        Cond::Ugt => less(out, t, dom, at, Cond::Ult, w, rhs, lhs),
        Cond::Ule => less(out, t, dom, at, Cond::Ult, w, rhs, lhs).opposite(),
        Cond::Slt => less(out, t, dom, at, Cond::Slt, w, lhs, rhs),
        Cond::Sge => less(out, t, dom, at, Cond::Slt, w, lhs, rhs).opposite(),
        Cond::Sgt => less(out, t, dom, at, Cond::Slt, w, rhs, lhs),
        Cond::Sle => less(out, t, dom, at, Cond::Slt, w, rhs, lhs).opposite(),
        Cond::Eq | Cond::Ne => Truth::Unknown,
    }
}
