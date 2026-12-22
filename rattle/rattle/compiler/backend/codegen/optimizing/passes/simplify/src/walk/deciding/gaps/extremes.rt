// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lower or the higher of two words, as a select on their order gives it.

ghost {
  from Rattle.simplify.specs.Rules.Gaps use ChosenBy, GapFrom, Hinted, PartOf, Strict, WholeOf
};
ghost { from Rattle.simplify.specs.Walk.Told use Readable as Readable_ };
ghost { from RattleLemmas.Options use IfSome };

use crate::walk::deciding::gaps::{Hint, Wholes, slot};
use crate::walk::state::Tables;
use crate::walk::tables::values::{Values, def};
use machine::Width;
use mid::{Cond, Func, Inst, Operand, Reg, Test};
use mid_func::operand::{imm, reg, same};

/// `yes` where `one < other`, and else `no`.
#[derive(Clone, Copy)]
pub struct Chosen {
    one: Reg,
    other: Reg,
    yes: Operand,
    no: Operand,
}

fn chosen(out: &Func, v: &Values, r: Reg) -> Option<Chosen>
    requires { Readable_ out.now v.now × (r.id < out.now.nregs) }
    ensures { IfSome result (ChosenBy out.now v.now r) }
{
    let Inst::Select {
        test: Test::Int {
            cond: Cond::Ult,
            w,
            lhs: Operand::Reg { reg: one },
            rhs: Operand::Reg { reg: other },
        },
        yes,
        no,
        ..
    } = def(out, v, reg(r))
    else {
        return None;
    };
    if !v.known_of(reg(one)).fits(w) || !v.known_of(reg(other)).fits(w) {
        return None;
    }
    Some(Chosen {
        one,
        other,
        yes,
        no,
    })
}

pub fn least_of(out: &Func, v: &Values, r: Reg) -> Option<Wholes>
    requires { Readable_ out.now v.now × (r.id < out.now.nregs) }
    ensures { IfSome result (PartOf out.now v.now r) }
{
    let it = chosen(out, v, r)?;
    let (one, other) = (it.one, it.other);
    if same(it.yes, reg(one)) && same(it.no, reg(other)) {
        Some(Wholes { one, other })
    } else {
        None
    }
}

pub fn greatest_of(out: &Func, v: &Values, r: Reg) -> Option<Wholes>
    requires { Readable_ out.now v.now × (r.id < out.now.nregs) }
    ensures { IfSome result (WholeOf out.now v.now r) }
{
    let it = chosen(out, v, r)?;
    let (one, other) = (it.one, it.other);
    if same(it.yes, reg(other)) && same(it.no, reg(one)) {
        Some(Wholes { one, other })
    } else {
        None
    }
}

/// The register twice, if `r` is the lesser of it and a number.
pub fn capped(out: &Func, v: &Values, r: Reg) -> Option<Wholes>
    requires { Readable_ out.now v.now × (r.id < out.now.nregs) }
    ensures { IfSome result (PartOf out.now v.now r) }
{
    let Inst::Select {
        test: Test::Int {
            cond: Cond::Ugt,
            w: Width::W64,
            lhs: Operand::Reg { reg: one },
            rhs: Operand::Imm { bits },
        },
        yes,
        no,
        ..
    } = def(out, v, reg(r))
    else {
        return None;
    };
    if same(yes, imm(bits)) && same(no, reg(one)) {
        Some(Wholes { one, other: one })
    } else {
        None
    }
}

/// How far `low` lies below `high`, given that `p + strict <= q`, where `q` is the lesser of
/// `high` and another word.
pub fn under_cap(
    out: &Func,
    v: &Values,
    p: Reg,
    q: Reg,
    strict: i64,
    low: Reg,
    high: Reg,
) -> Option<i64>
    requires {
        Readable_ out.now v.now × (p.id < out.now.nregs) × (q.id < out.now.nregs) × Strict strict
    }
    ensures { GapFrom out.now v.now p q strict low high result }
{
    let wholes = beside(out, v, q, high)?;
    if p.id == low.id && wholes.one.id == high.id {
        Some(strict)
    } else {
        None
    }
}

/// The two of which `r` is the lesser, with `high` first where it is one of them.
fn beside(out: &Func, v: &Values, r: Reg, high: Reg) -> Option<Wholes>
    requires { Readable_ out.now v.now × (r.id < out.now.nregs) }
    ensures { IfSome result (PartOf out.now v.now r) }
{
    let Some(Wholes { one, other }) = least_of(out, v, r) else {
        return capped(out, v, r);
    };
    if other.id == high.id {
        return Some(Wholes {
            one: other,
            other: one,
        });
    }
    Some(Wholes { one, other })
}

/// The register of which `r` is the lesser beside a number, or `r`.
pub fn uncapped(out: &Func, v: &Values, r: Reg) -> Reg
    requires { Readable_ out.now v.now × (r.id < out.now.nregs) }
{
    match capped(out, v, r) {
        Some(wholes) => wholes.one,
        None => r,
    }
}

/// Where `least` is the lesser of two registers, the test may say how `of` lies to each.
pub fn note_parts(out: &Func, t: &mut Tables, of: Reg, least: Reg, hint: Hint)
    requires { Readable_ out.now t.old.values × (least.id < out.now.nregs) }
    ensures { Hinted t.old t.new }
{
    if let Some(Wholes { one, other }) = least_of(out, &t.values, least) {
        t.hints.put(slot(of, one), hint);
        t.hints.put(slot(of, other), hint);
    }
}
