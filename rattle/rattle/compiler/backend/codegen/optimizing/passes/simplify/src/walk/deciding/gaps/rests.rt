// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests of a word against a number, decided by the gap between two registers.

ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.types use Cond, Operand, Test-Type as Test };
ghost {
  from Rattle.simplify.specs.Rules.Gaps use
    Asked, AtLeast, Compared, FailsIf, HasRoom, HoldsIf, SaysOf
};
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use super::{Hint, Limit, SLOTS, is_below, slot, sum_of};
use crate::values::known::Truth;
use crate::walk::deciding::conditions;
use crate::walk::state::Tables;
use crate::walk::tables::values::def;
use ids::Label;
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Reg, Test};
use mid_flow::dom::Dom;
use mid_func::operand::reg;

/// The largest number that a gap is asked for.
const MAX_REST: u64 = 0x1000_0000;

fn holds_if(known: bool) -> Truth
    ensures { HoldsIf known result }
{
    if known { Truth::Holds } else { Truth::Unknown }
}

fn fails_if(known: bool) -> Truth
    ensures { FailsIf known result }
{
    if known { Truth::Fails } else { Truth::Unknown }
}

/// Decides a test of `end - from` against a number, from the gap between the two.
fn by_rest(out: &Func, t: &Tables, dom: &Dom, at: Label, test: Test) -> Truth
    requires { Asked out.now t.now dom.now at × LiveTest out.now test }
    ensures { SaysOf out.now t.now dom.now at test result }
{
    let Test::Int {
        cond,
        w: Width::W64,
        lhs,
        rhs: Operand::Imm { bits },
    } = test
    else {
        return Truth::Unknown;
    };
    let Inst::Bin {
        op: BinOp::Sub,
        s: Size::S64,
        lhs: Operand::Reg { reg: end },
        rhs: Operand::Reg { reg: from },
        ..
    } = def(out, &t.values, lhs)
    else {
        return Truth::Unknown;
    };
    // `is_below` takes a small number.
    if bits > MAX_REST {
        return Truth::Unknown;
    }
    let reaches = is_below(out, t, dom, at, from, end, bits as i64);
    let passes = is_below(out, t, dom, at, from, end, bits as i64 + 1);
    match cond {
        Cond::Uge => holds_if(reaches),
        Cond::Ult => fails_if(reaches),
        Cond::Ugt => holds_if(passes),
        Cond::Ne => holds_if(passes),
        Cond::Ule => fails_if(passes),
        Cond::Eq => fails_if(passes),
        Cond::Slt | Cond::Sle | Cond::Sgt | Cond::Sge => Truth::Unknown,
    }
}

/// Whether `a` is `end - from` less a number, and the gap between the two leaves it `least`.
fn leaves(out: &Func, t: &Tables, dom: &Dom, at: Label, a: Reg, least: u64) -> bool
    requires { Asked out.now t.now dom.now at × (a.id < out.now.nregs) × (least ≤ 268435457) }
    ensures { T result → AtLeast out.now t.now dom.now at a least }
{
    let sum = sum_of(out, &t.values, a);
    if sum.by >= 0 {
        return false;
    }
    let wanted = least + (0 - sum.by) as u64;
    if wanted > MAX_REST {
        return false;
    }
    let Inst::Bin {
        op: BinOp::Sub,
        s: Size::S64,
        lhs: Operand::Reg { reg: end },
        rhs: Operand::Reg { reg: from },
        ..
    } = def(out, &t.values, reg(sum.base))
    else {
        return false;
    };
    is_below(out, t, dom, at, from, end, wanted as i64)
}

/// Decides an order of such a word and a number.
fn by_less(out: &Func, t: &Tables, dom: &Dom, at: Label, cond: Cond, a: Reg, bits: u64) -> Truth
    requires { Asked out.now t.now dom.now at × (a.id < out.now.nregs) }
    ensures {
        SaysOf out.now t.now dom.now at
          (Test.Int cond Width.W64 (Operand.Reg a) (Operand.Imm bits))
          result
    }
{
    if bits > MAX_REST {
        return Truth::Unknown;
    }
    match cond {
        Cond::Uge => holds_if(leaves(out, t, dom, at, a, bits)),
        Cond::Ult => fails_if(leaves(out, t, dom, at, a, bits)),
        Cond::Ugt => holds_if(leaves(out, t, dom, at, a, bits + 1)),
        Cond::Ule => fails_if(leaves(out, t, dom, at, a, bits + 1)),
        _ => Truth::Unknown,
    }
}

/// Whether a difference is 0, from whether its operands are equal.
fn is_tie(out: &Func, t: &Tables, dom: &Dom, at: Label, a: Reg) -> Truth
    requires { Asked out.now t.now dom.now at × (a.id < out.now.nregs) }
    ensures {
        SaysOf out.now t.now dom.now at
          (Test.Int Cond.Eq Width.W64 (Operand.Reg a) (Operand.Imm 0))
          result
    }
{
    let Inst::Bin {
        op: BinOp::Sub,
        s: Size::S64,
        lhs: Operand::Reg { reg: end },
        rhs: Operand::Reg { reg: from },
        ..
    } = def(out, &t.values, reg(a))
    else {
        return Truth::Unknown;
    };
    let (cond, w, lhs, rhs) = (Cond::Eq, Width::W64, reg(end), reg(from));
    conditions::decide(t, dom, at, Test::Int { cond, w, lhs, rhs })
}

fn by_tie(out: &Func, t: &Tables, dom: &Dom, at: Label, cond: Cond, a: Reg, bits: u64) -> Truth
    requires { Asked out.now t.now dom.now at × (a.id < out.now.nregs) }
    ensures {
        SaysOf out.now t.now dom.now at
          (Test.Int cond Width.W64 (Operand.Reg a) (Operand.Imm bits))
          result
    }
{
    if bits != 0 {
        return Truth::Unknown;
    }
    match cond {
        Cond::Eq => is_tie(out, t, dom, at, a),
        Cond::Ne => is_tie(out, t, dom, at, a).opposite(),
        _ => Truth::Unknown,
    }
}

/// `by`, if the hint's test is of it and `own`, and was made on the way here.
fn compared(
    out: &Func,
    t: &Tables,
    dom: &Dom,
    at: Label,
    hint: Hint,
    own: Reg,
    by: Reg,
) -> Option<Reg>
    requires { Asked out.now t.now dom.now at }
    ensures { IfSome result (Compared out.now t.now dom.now at) }
{
    if hint.lhs.id as usize >= out.nregs || hint.rhs.id as usize >= out.nregs {
        return None;
    }
    let (lhs, rhs) = (reg(hint.lhs), reg(hint.rhs));
    let found = conditions::recorded_int(&t.table, dom, at, Cond::Ult, hint.w, lhs, rhs);
    if found == Truth::Unknown {
        return None;
    }
    let low = sum_of(out, &t.values, hint.lhs).base;
    let high = sum_of(out, &t.values, hint.rhs).base;
    if low.id == own.id && high.id == by.id {
        return Some(high);
    }
    if high.id == own.id && low.id == by.id {
        return Some(low);
    }
    None
}

/// The register that `base` was first compared with.
pub fn limit_of(out: &Func, t: &Tables, dom: &Dom, at: Label, base: Reg) -> Option<Reg>
    requires { Asked out.now t.now dom.now at }
    ensures { IfSome result (Compared out.now t.now dom.now at) }
{
    let Limit { of, by, walk } = t.hints.limits[base.id as usize % SLOTS];
    if walk != t.hints.walk || of.id != base.id {
        return None;
    }
    let place = slot(base, by);
    match compared(out, t, dom, at, t.hints.newest[place], base, by) {
        None => compared(out, t, dom, at, t.hints.older[place], base, by),
        found => found,
    }
}

/// Whether `a + room` is at most the limit of the base of `a`.
fn has_room(out: &Func, t: &Tables, dom: &Dom, at: Label, a: Reg, room: u64) -> bool
    requires { Asked out.now t.now dom.now at × (a.id < out.now.nregs) × (room ≤ 268435456) }
    ensures { T result → HasRoom out.now t.now dom.now at a room }
{
    let base = sum_of(out, &t.values, a).base;
    let Some(above) = limit_of(out, t, dom, at, base) else {
        return false;
    };
    is_below(out, t, dom, at, a, above, room as i64)
}

/// Decides a test of whether a sum would wrap, from the gap to a word above.
fn by_room(out: &Func, t: &Tables, dom: &Dom, at: Label, cond: Cond, a: Reg, bits: u64) -> Truth
    requires { Asked out.now t.now dom.now at × (a.id < out.now.nregs) }
    ensures {
        SaysOf out.now t.now dom.now at
          (Test.Int cond Width.W64 (Operand.Reg a) (Operand.Imm bits))
          result
    }
{
    let room = u64::MAX - bits;
    if room >= MAX_REST {
        return Truth::Unknown;
    }
    match cond {
        Cond::Ule => holds_if(has_room(out, t, dom, at, a, room)),
        Cond::Ugt => fails_if(has_room(out, t, dom, at, a, room)),
        Cond::Ult => holds_if(has_room(out, t, dom, at, a, room + 1)),
        Cond::Uge => fails_if(has_room(out, t, dom, at, a, room + 1)),
        _ => Truth::Unknown,
    }
}

pub fn decide(out: &Func, t: &Tables, dom: &Dom, at: Label, test: Test) -> Truth
    requires { Asked out.now t.now dom.now at × LiveTest out.now test }
    ensures { SaysOf out.now t.now dom.now at test result }
{
    if let Test::Int {
        cond,
        w: Width::W64,
        lhs: Operand::Reg { reg: a },
        rhs: Operand::Imm { bits },
    } = test
    {
        let roomy = by_room(out, t, dom, at, cond, a, bits);
        if roomy != Truth::Unknown {
            return roomy;
        }
        let tied = by_tie(out, t, dom, at, cond, a, bits);
        if tied != Truth::Unknown {
            return tied;
        }
        let left = by_less(out, t, dom, at, cond, a, bits);
        if left != Truth::Unknown {
            return left;
        }
    }
    by_rest(out, t, dom, at, test)
}
