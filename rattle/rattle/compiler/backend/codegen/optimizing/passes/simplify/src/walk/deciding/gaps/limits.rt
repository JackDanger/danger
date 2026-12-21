// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An order by way of the register with which a counter was first compared.

ghost { from Rattle.simplify.specs.Rules.Gaps use Asked, BelowBy, Strict };
ghost { from Rattle.simplify.specs.Walk.Told use Readable as Readable_ };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::deciding::gaps;
use crate::walk::deciding::gaps::rests::limit_of;
use crate::walk::deciding::gaps::{Wholes, is_part_below, is_within, sum_of, wholes_of};
use crate::walk::state::Tables;
use crate::walk::tables::values::{Values, def};
use ids::Label;
use mid::{BinOp, Func, Inst, Reg};
use mid_flow::dom::Dom;
use mid_func::operand::reg;

/// Whether the first reads a phi, and the second is a difference or a choice.
fn may_pass(out: &Func, v: &Values, counter: Reg, limit: Reg) -> bool
    requires { Readable_ out.now v.now × (counter.id < out.now.nregs) × (limit.id < out.now.nregs) }
{
    let Inst::Move { .. } = def(out, v, reg(counter)) else {
        return false;
    };
    let made = def(out, v, reg(limit));
    matches!(made, Inst::Bin { op: BinOp::Sub, .. } | Inst::Select { .. })
}

/// Whether `limit + strict <= b`, also by the parts of its parts.
fn is_under(out: &Func, t: &Tables, dom: &Dom, at: Label, limit: Reg, b: Reg, strict: i64) -> bool
    requires {
        Asked out.now t.now dom.now at
        × (limit.id < out.now.nregs)
        × (b.id < out.now.nregs)
        × Strict strict
    }
    ensures { T result → BelowBy out.now t.now dom.now at limit b strict }
{
    if is_within(out, t, dom, at, limit, b, strict) {
        return true;
    }
    let Some(Wholes { one, other }) = wholes_of(out, &t.values, limit) else {
        return false;
    };
    if is_part_below(out, t, dom, at, one, b, strict) {
        return true;
    }
    is_part_below(out, t, dom, at, other, b, strict)
}

/// Whether `a + strict <= b`, where `a` counts up to a limit that is at most `b`.
pub fn is_below(out: &Func, t: &Tables, dom: &Dom, at: Label, a: Reg, b: Reg, strict: i64) -> bool
    requires {
        Asked out.now t.now dom.now at
        × (a.id < out.now.nregs)
        × (b.id < out.now.nregs)
        × Strict strict
    }
    ensures { T result → BelowBy out.now t.now dom.now at a b strict }
{
    let base = sum_of(out, &t.values, a).base;
    let Some(limit) = limit_of(out, t, dom, at, base) else {
        return false;
    };
    if limit.id == b.id || !may_pass(out, &t.values, base, limit) {
        return false;
    }
    if gaps::is_below(out, t, dom, at, a, limit, strict) {
        return is_under(out, t, dom, at, limit, b, 0);
    }
    if !gaps::is_below(out, t, dom, at, a, limit, 0) {
        return false;
    }
    is_under(out, t, dom, at, limit, b, strict)
}
