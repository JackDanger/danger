// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Registers that hold the same: moves pass it on, and so do sums with one number.

ghost { from Rattle.simplify.specs.Variants use a_fact_ahead, a_fact_is, a_fact_same };
ghost { from Rattle.simplify.specs.Checks.Versions use Derived, Fits, living };
ghost { from Rattle.versions_theory.specs.Lemmas.Alike use Matched, Paired };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::motion::versions::check::facts::Alive;
use crate::motion::versions::plan::{Fact, Plan};
use machine::Size;
use mid::{BinOp, Inst, Operand, Reg};

/// Whether the two hold the same, by their names or by a fact.
pub fn are_same(a: &Alive, plan: &Plan, one: Reg, other: Reg) -> bool
    requires { Fits a.now }
    ensures { T result → Matched (living plan.now a.now) one other }
{
    if one.id == other.id {
        return true;
    }
    if a.finds(plan, Fact::Same { one, other }) {
        return true;
    }
    let (one, other) = (other, one);
    a.finds(plan, Fact::Same { one, other })
}

pub fn sets(a: &Alive, plan: &Plan, inst: &Inst, of: Reg, number: u64) -> bool
    ensures { T result → Derived plan.now a.now inst.now (a_fact_is of number) }
{
    let line = *inst;
    let Inst::Move {
        dst,
        src: Operand::Imm { bits },
    } = line
    else {
        return false;
    };
    if dst.id != of.id {
        return false;
    }
    bits == number
}

pub fn steps(a: &Alive, plan: &Plan, inst: &Inst, sum: Reg, of: Reg, size: Size, by: u64) -> bool
    ensures { T result → Derived plan.now a.now inst.now (a_fact_ahead sum of size by) }
{
    let line = *inst;
    let Inst::Bin {
        op: BinOp::Add,
        s,
        dst,
        lhs: Operand::Reg { reg },
        rhs: Operand::Imm { bits },
    } = line
    else {
        return false;
    };
    if s != size || dst.id != sum.id || reg.id != of.id || bits != by {
        return false;
    }
    of.id != sum.id
}

/// Whether fact `k` has `kept` as far ahead of what `from` holds.
fn is_ahead(a: &Alive, plan: &Plan, k: usize, kept: Reg, from: Reg, size: Size, step: u64) -> bool
    requires { Fits a.now × (k < a.now.set.len) }
    ensures { T result → Paired (living plan.now a.now) kept from size step }
{
    let Fact::Ahead { dst, of, s, by } = plan.facts[a.set.first as usize + k] else {
        return false;
    };
    if !a.on[k] || dst.id != kept.id || s != size || by != step {
        return false;
    }
    are_same(a, plan, of, from)
}

fn runs_ahead(a: &Alive, plan: &Plan, kept: Reg, from: Reg, size: Size, step: u64) -> bool
    requires { Fits a.now }
    ensures { T result → Paired (living plan.now a.now) kept from size step }
{
    for k in 0..a.set.len as usize {
        if is_ahead(a, plan, k, kept, from, size, step) {
            return true;
        }
    }
    false
}

fn moves(a: &Alive, plan: &Plan, inst: &Inst, kept: Reg, new: Reg) -> bool
    requires { Fits a.now × ¬ (kept.id ≡ new.id) }
    ensures { T result → Derived plan.now a.now inst.now (a_fact_same kept new) }
{
    let line = *inst;
    let Inst::Move {
        dst,
        src: Operand::Reg { reg },
    } = line
    else {
        return false;
    };
    if dst.id != new.id {
        return false;
    }
    are_same(a, plan, kept, reg)
}

fn moves_number(a: &Alive, plan: &Plan, inst: &Inst, kept: Reg, new: Reg) -> bool
    requires { Fits a.now × ¬ (kept.id ≡ new.id) }
    ensures { T result → Derived plan.now a.now inst.now (a_fact_same kept new) }
{
    let line = *inst;
    let Inst::Move {
        dst,
        src: Operand::Imm { bits },
    } = line
    else {
        return false;
    };
    if dst.id != new.id {
        return false;
    }
    a.finds(plan, Fact::Is { of: kept, bits })
}

fn adds(a: &Alive, plan: &Plan, inst: &Inst, kept: Reg, new: Reg) -> bool
    requires { Fits a.now × ¬ (kept.id ≡ new.id) }
    ensures { T result → Derived plan.now a.now inst.now (a_fact_same kept new) }
{
    let line = *inst;
    let Inst::Bin {
        op: BinOp::Add,
        s,
        dst,
        lhs: Operand::Reg { reg },
        rhs: Operand::Imm { bits },
    } = line
    else {
        return false;
    };
    if dst.id != new.id {
        return false;
    }
    runs_ahead(a, plan, kept, reg, s, bits)
}

/// Whether the line gives `new` what `kept` holds.
fn takes(a: &Alive, plan: &Plan, inst: &Inst, kept: Reg, new: Reg) -> bool
    requires { Fits a.now }
    ensures { T result → Derived plan.now a.now inst.now (a_fact_same kept new) }
{
    if kept.id == new.id {
        return false;
    }
    if moves(a, plan, inst, kept, new) {
        return true;
    }
    if moves_number(a, plan, inst, kept, new) {
        return true;
    }
    adds(a, plan, inst, kept, new)
}

pub fn joins(a: &Alive, plan: &Plan, inst: &Inst, one: Reg, other: Reg) -> bool
    requires { Fits a.now }
    ensures { T result → Derived plan.now a.now inst.now (a_fact_same one other) }
{
    if takes(a, plan, inst, one, other) {
        return true;
    }
    takes(a, plan, inst, other, one)
}
