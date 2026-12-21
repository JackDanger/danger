//===- InstCombineAndOrXor.cpp --------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Flags that say whether one register lies in a span of numbers. Two of them, both wanted or
//! either wanted, are often one.

ghost { from Rattle.machine.specs.Sizes use width as widthIs };
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest };
ghost {
  from Rattle.simplify.specs.Walk.Reading use
    Joined as Joined_, SaidBy, SpanOk, Tested as Tested_, Twinned, Unmoved, in_span, in_twins
};
ghost { from Rattle.simplify.specs.Walk.Spans use Passing, Selected };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Both as Both_, Holding, Live, Readable as Readable_, Valued, WalkOk, out_of, word_of
};
ghost { from Rattle.walk_rules.specs.Lemmas.Arms.Kit use On };
ghost { from RattleLemmas.Widths use bits as width_bits };

use crate::walk::arith;
use crate::walk::deciding::members;
use crate::walk::deciding::ways::Way;
use crate::walk::state::{Dest, Walk};
use crate::walk::tables::values::{Values, def};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Test};
use mid_func::operand::{imm, same};
use support::word;

/// The low `w` bits of `of` are from `lo` to `hi`, as unsigned numbers.
#[derive(Clone, Copy)]
pub struct Span {
    pub of: Operand,
    pub w: Width,
    pub lo: u64,
    pub hi: u64,
}

/// Two spans that differ in one bit: `of` is in one of them just where `of | bit` is in the higher.
#[derive(Clone, Copy)]
pub struct Twins {
    pub higher: Span,
    pub bit: u64,
}

/// The span of `of` that passes `cond` against `n`, if those numbers are one span.
pub fn tested(cond: Cond, w: Width, of: Operand, n: u64) -> Option<Span>
    requires { n < 2 ^ width_bits (widthIs w) }
    ensures { Tested_ cond w of n result }
{
    let most = word::mask(w);
    let positive = most >> 1;
    let (lo, hi) = match cond {
        Cond::Eq => (n, n),
        Cond::Ne if n == 0 => (1, most),
        Cond::Uge => (n, most),
        Cond::Ule => (0, n),
        Cond::Ugt if n < most => (n + 1, most),
        Cond::Ult if n > 0 => (0, n - 1),
        Cond::Sge if n <= positive => (n, positive),
        Cond::Sgt if n < positive => (n + 1, positive),
        _ => return None,
    };
    Some(Span { of, w, lo, hi })
}

/// Looks through a sum with a number, unless the span of what was added to wraps.
pub fn unmoved(out: &Func, v: &Values, span: Span) -> Span
    requires { Readable_ out.now v.now × Live out.now span.of × SpanOk span }
    ensures { Unmoved out.now v.now span result }
{
    let w = span.w;
    let parts = arith::parts_of(out, v, word::size_for(w), span.of);
    let lo = word::low(w, word::sub(span.lo, parts.by));
    let hi = word::low(w, word::sub(span.hi, parts.by));
    if lo > hi {
        return span;
    }
    Span {
        of: parts.from,
        w,
        lo,
        hi,
    }
}

pub fn said_by(out: &Func, v: &Values, flag: Operand) -> Option<Span>
    requires { Readable_ out.now v.now × Live out.now flag }
    ensures { SaidBy out.now v.now flag result }
{
    let Inst::Set { test, .. } = def(out, v, flag) else {
        return None;
    };
    let Test::Int {
        cond,
        w,
        lhs,
        rhs: Operand::Imm { bits },
    } = test
    else {
        return None;
    };
    let span = tested(cond, w, lhs, word::low(w, bits))?;
    Some(unmoved(out, v, span))
}

/// The one span that `a op b` tests, if there is one.
fn joined(out: &Func, v: &Values, op: BinOp, s: Size, a: Operand, b: Operand) -> Option<Span>
    requires { Readable_ out.now v.now × Live out.now a × Live out.now b }
    ensures { Joined_ out.now v.now op s a b result }
{
    let x = said_by(out, v, a)?;
    let y = said_by(out, v, b)?;
    if x.w != y.w || !same(x.of, y.of) {
        return None;
    }
    let (of, w) = (x.of, x.w);
    let least_lo = u64::min(x.lo, y.lo);
    let most_lo = u64::max(x.lo, y.lo);
    let least_hi = u64::min(x.hi, y.hi);
    let most_hi = u64::max(x.hi, y.hi);
    if op == BinOp::And && most_lo <= least_hi {
        return Some(Span {
            of,
            w,
            lo: most_lo,
            hi: least_hi,
        });
    }
    if op == BinOp::Or && (most_lo <= least_hi || most_lo - least_hi == 1) {
        return Some(Span {
            of,
            w,
            lo: least_lo,
            hi: most_hi,
        });
    }
    None
}

/// The span that passes both the test and the flag's own test.
fn passing(out: &Func, v: &Values, test: Test, flag: Operand) -> Option<Span>
    requires { Readable_ out.now v.now × LiveTest out.now test × Live out.now flag }
    ensures { Passing out.now v.now test flag result }
{
    let Test::Int {
        cond,
        w,
        lhs,
        rhs: Operand::Imm { bits },
    } = test
    else {
        return None;
    };
    let y = said_by(out, v, flag)?;
    let asked = tested(cond, w, lhs, word::low(w, bits))?;
    let x = unmoved(out, v, asked);
    let lo = u64::max(x.lo, y.lo);
    let hi = u64::min(x.hi, y.hi);
    if x.w != y.w || !same(x.of, y.of) || lo > hi {
        return None;
    }
    Some(Span {
        of: x.of,
        w: x.w,
        lo,
        hi,
    })
}

/// The one span that a select of a flag and 0 tests, if there is one.
pub fn selected(out: &Func, v: &Values, test: Test, yes: Operand, no: Operand) -> Option<Span>
    requires { Readable_ out.now v.now × LiveTest out.now test × Live out.now yes × Live out.now no }
    ensures { Selected out.now v.now test yes no result }
{
    if same(no, imm(0)) {
        return passing(out, v, test, yes);
    }
    if !same(yes, imm(0)) {
        return None;
    }
    let Way::When { test: other } = (Way::When { test }).not() else {
        return None;
    };
    passing(out, v, other, no)
}

fn twin_spans(out: &Func, v: &Values, s: Size, a: Operand, b: Operand) -> Option<Twins>
    requires { Readable_ out.now v.now × Live out.now a × Live out.now b }
    ensures { Twinned out.now v.now s a b result }
{
    let x = said_by(out, v, a)?;
    let y = said_by(out, v, b)?;
    if x.w != y.w || !same(x.of, y.of) || x.lo >= y.lo || x.hi >= y.hi {
        return None;
    }
    let k = u64::trailing_zeros(y.lo - x.lo);
    let bit = 1u64 << k;
    let above = x.lo >> k;
    if y.lo - x.lo != bit || y.hi - x.hi != bit || x.hi >> k != above || above % 2 != 0 {
        return None;
    }
    Some(Twins { higher: y, bit })
}

pub fn flag(w: &mut Walk, dest: Dest, span: Span) -> Operand
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) span.of × SpanOk span
    }
    ensures { Valued w.old w.new dest (Holding span.of) (word_of (in_span span)) result }
{
    if span.lo == span.hi {
        let test = Test::Int {
            cond: Cond::Eq,
            w: span.w,
            lhs: span.of,
            rhs: imm(span.lo),
        };
        return arith::set(w, dest, test);
    }
    let s = word::size_for(span.w);
    let back = word::low(word::width_of(s), word::neg(span.lo));
    let lhs = arith::added(w, Dest::Fresh, s, span.of, back);
    let test = Test::Int {
        cond: Cond::Ule,
        w: span.w,
        lhs,
        rhs: imm(span.hi - span.lo),
    };
    arith::set(w, dest, test)
}

fn either(w: &mut Walk, dest: Dest, t: Twins) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) t.higher.of
        × SpanOk t.higher
        × (t.bit < 2 ^ 64)
    }
    ensures { Valued w.old w.new dest (Holding t.higher.of) (word_of (in_twins t)) result }
{
    let Span {
        of,
        w: width,
        lo,
        hi,
    } = t.higher;
    let s = word::size_for(width);
    let raised = arith::plain(w, Dest::Fresh, BinOp::Or, s, of, imm(t.bit));
    flag(
        w,
        dest,
        Span {
            of: raised,
            w: width,
            lo,
            hi,
        },
    )
}

/// `a op b`, as one flag where the two test spans that fit together.
pub fn of_flags(w: &mut Walk, dest: Dest, op: BinOp, s: Size, a: Operand, b: Operand) -> Operand
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × Live (out_of w.old) b
    }
    ensures { Valued w.old w.new dest (Both_ a b) (word_of (On s op a b)) result }
{
    if let Some(span) = joined(w.out, &w.t.values, op, s, a, b) {
        return flag(w, dest, span);
    }
    if op != BinOp::Or {
        return arith::plain(w, dest, op, s, a, b);
    }
    if let Some(t) = twin_spans(w.out, &w.t.values, s, a, b) {
        return either(w, dest, t);
    }
    if let Some(set) = members::of_both(w, dest, s, a, b) {
        return members::flag(w, dest, set);
    }
    // In `(c | a) | b` the twins may be `a` and `b`.
    if let Inst::Bin {
        op: BinOp::Or,
        s: size,
        lhs,
        rhs,
        ..
    } = def(w.out, &w.t.values, a)
    {
        if size == s {
            if let Some(t) = twin_spans(w.out, &w.t.values, s, rhs, b) {
                let both = either(w, Dest::Fresh, t);
                return arith::plain(w, dest, op, s, lhs, both);
            }
        }
    }
    arith::plain(w, dest, op, s, a, b)
}
