// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Saturating sums and differences of signed numbers, as the lowering's `by_order` writes them.

ghost {
  from Rattle.vector.specs.Lanes.Clamps use
    AddsOf, BelowOf, FlagOf, HeldBy, LimitOf, Negative, end_at
};
ghost { from Rattle.vector.specs.View use InTable };

use crate::rows::clamps::{Held, alike, alike_in, behind, fits, unextended, written};
use crate::turn::Turn;
use machine::Width;
use mid::{BinOp, Cond, Func, Inst, Operand, Test};
use mid_func::operand::{imm, reg, same};
use support::word;

/// A test that `less` is below `more`, as signed numbers of `w` bits.
#[derive(Clone, Copy)]
struct Below {
    w: Width,
    less: Operand,
    more: Operand,
}

fn below_in(test: Test) -> Option<Below>
    ensures { BelowOf test result }
{
    match test {
        Test::Int {
            cond: Cond::Slt,
            w,
            lhs,
            rhs,
        } => Some(Below {
            w,
            less: lhs,
            more: rhs,
        }),
        Test::Int {
            cond: Cond::Sgt,
            w,
            lhs,
            rhs,
        } => Some(Below {
            w,
            less: rhs,
            more: lhs,
        }),
        _ => None,
    }
}

/// The test whose outcome the flag is.
fn flag(f: &Func, t: &Turn, a: Operand) -> Option<Below>
    requires { InTable f.now t.now }
    ensures { FlagOf f.now t.now a result }
{
    let Inst::Set { test, .. } = written(f, t, a)? else {
        return None;
    };
    below_in(unextended(f, t, test))
}

fn is_negative(f: &Func, t: &Turn, test: Below, w: Width, y: Operand) -> bool
    requires { InTable f.now t.now }
    ensures { result ≡ true → Negative f.now t.now test w y }
{
    test.w == w && same(test.more, imm(0)) && alike(f, t, test.less, y)
}

/// The least signed number of `w` bits, or the greatest.
fn end_of(w: Width, least: bool) -> u64
    ensures { result ≡ end_at w least }
{
    if least {
        word::mask(w) / 2 + 1
    } else {
        word::mask(w) / 2
    }
}

/// Whether `a` is the least signed number where `y` is negative and else the greatest, or with
/// `adds` false the other way round.
fn is_limit(f: &Func, t: &Turn, a: Operand, w: Width, y: Operand, adds: bool) -> bool
    requires { InTable f.now t.now }
    ensures { result ≡ true → LimitOf f.now t.now a w y adds }
{
    let Some(Inst::Select { test, yes, no, .. }) = written(f, t, a) else {
        return false;
    };
    let Some(sign) = below_in(unextended(f, t, test)) else {
        return false;
    };
    is_negative(f, t, sign, w, y)
        && same(yes, imm(end_of(w, adds)))
        && same(no, imm(end_of(w, !adds)))
}

/// Whether the row adds, where it adds or subtracts.
fn adds_of(op: BinOp) -> Option<bool>
    ensures { AddsOf op result }
{
    match op {
        BinOp::Add => Some(true),
        BinOp::Sub => Some(false),
        _ => None,
    }
}

/// The wrapped sum or difference where its order agrees with the sign of `y`, and else a limit.
pub fn clamped(f: &Func, t: &Turn, test: Test, yes: Operand, no: Operand) -> Option<Held>
    requires { InTable f.now t.now }
    ensures { HeldBy f.now t.now test yes no result }
{
    let Test::Int {
        cond: Cond::Eq,
        lhs,
        rhs,
        ..
    } = test
    else {
        return None;
    };
    let order = flag(f, t, lhs)?;
    let sign = flag(f, t, rhs)?;
    let w = order.w;
    let Inst::Bin {
        op,
        s,
        dst,
        lhs: x,
        rhs: y,
    } = behind(f, t, w, yes)?
    else {
        return None;
    };
    let adds = adds_of(op)?;
    let wrapped = if adds { order.less } else { order.more };
    let from = if adds { order.more } else { order.less };
    if fits(w, s)
        && alike_in(f, t, w, wrapped, reg(dst))
        && alike(f, t, from, x)
        && is_negative(f, t, sign, w, y)
        && is_limit(f, t, no, w, y, adds)
    {
        Some(Held::Signed { x, y, w, adds })
    } else {
        None
    }
}
