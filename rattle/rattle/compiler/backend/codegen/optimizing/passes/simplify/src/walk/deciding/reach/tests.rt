// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tests that the reach of a word decides: signed tests against numbers, and tests for
//! overflow.

ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.specs.Meaning use Regs, operand };
ghost { from Rattle.mid.types use Cond, Test-Type as Test };
ghost { from Rattle.simplify.specs.Rules.Gaps use Asked, AskedIn, SaysOf };
ghost { from Rattle.simplify.specs.Rules.Reach use Low, SaysIn };
ghost {
  from Rattle.simplify.specs.Rules.Reach.Tests use
    AboveNumber, Alike, BelowNumber, Exact, FlagOf, HasLow, Multiplies, Steps
};
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest };
ghost { from Rattle.simplify.specs.Walk.Told use Live };
ghost { from Rattle.walk_rules.specs.Lemmas.Signs use half };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from RattleLemmas.Words use truncate as cut };

use crate::values::known;
use crate::values::known::Truth;
use crate::walk::deciding::conditions::unextended;
use crate::walk::deciding::gaps::Question;
use crate::walk::deciding::reach::{Reach, exactly, most, reach};
use crate::walk::state::Tables;
use crate::walk::tables::values::{def, resolved};
use crate::walk::words::exact;
use ids::Label;
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Test};
use mid_flow::dom::Dom;
use mid_func::operand::{imm, reg, same};
use support::word;

/// Decides `x < n`.
fn below_number(r: Reach, w: Width, n: u64) -> Truth
    requires { Low w n }
    ensures { BelowNumber w r n result }
{
    if n <= most(w) {
        if r.above < n {
            Truth::Holds
        } else if n == 0 && r.below == 0 {
            Truth::Fails
        } else {
            Truth::Unknown
        }
    } else if r.below <= word::mask(w) - n + 1 {
        Truth::Fails
    } else {
        Truth::Unknown
    }
}

/// Decides `n < x`.
fn above_number(r: Reach, w: Width, n: u64) -> Truth
    requires { Low w n }
    ensures { AboveNumber w r n result }
{
    if n <= most(w) {
        if r.above <= n {
            Truth::Fails
        } else {
            Truth::Unknown
        }
    } else if r.below <= word::mask(w) - n {
        Truth::Holds
    } else {
        Truth::Unknown
    }
}

/// Whether `low` is the word, or what it extends.
fn has_low(q: &Question, w: Width, whole: Operand, low: Operand) -> bool
    requires { AskedIn q.now × Live q.now.out.now whole }
    ensures { T result → HasLow q.now w whole low }
{
    same(whole, low) || same(unextended(q.out, &q.t.values, w, whole), low)
}

/// Whether `made` is the operation of the two words, in this order, and does not overflow.
fn is_exact(q: &Question, w: Width, made: Operand, op: BinOp, a: Operand, b: Operand) -> bool
    requires { AskedIn q.now × Live q.now.out.now made }
    ensures { T result → Exact q.now w made op a b }
{
    let Inst::Bin {
        op: found,
        s,
        lhs,
        rhs,
        ..
    } = def(q.out, &q.t.values, made)
    else {
        return false;
    };
    if found != op || word::bits(w) > word::bits(word::width_of(s)) {
        return false;
    }
    if !has_low(q, w, lhs, a) || !has_low(q, w, rhs, b) {
        return false;
    }
    let (first, second) = (reach(q, w, lhs), reach(q, w, rhs));
    match exactly(op, w, first, second) {
        Some(_) => true,
        None => false,
    }
}

/// Decides `sum < from`, where the sum adds a number other than 0 to `from` and does not overflow.
fn below_term(q: &Question, w: Width, sum: Operand, from: Operand) -> Truth
    requires { AskedIn q.now × Live q.now.out.now sum }
    ensures { Steps q.now w sum from result }
{
    let Inst::Bin {
        rhs: Operand::Imm { bits },
        ..
    } = def(q.out, &q.t.values, sum)
    else {
        return Truth::Unknown;
    };
    let step = word::low(w, bits);
    if step == 0 || !is_exact(q, w, sum, BinOp::Add, from, imm(bits)) {
        return Truth::Unknown;
    }
    known::truth_of(step > most(w))
}

/// A sum that fits is below one term just where the other is negative.
fn below_by_sign(q: &Question, w: Width, sum: Operand, term: Operand) -> Truth
    requires { AskedIn q.now × Live q.now.out.now sum }
    ensures { SaysIn q.now (Test.Int Cond.Slt w sum term) result }
{
    let Inst::Bin { lhs, rhs, .. } = def(q.out, &q.t.values, sum) else {
        return Truth::Unknown;
    };
    if is_exact(q, w, sum, BinOp::Add, term, rhs) {
        return below_number(reach(q, w, rhs), w, 0);
    }
    if is_exact(q, w, sum, BinOp::Add, lhs, term) {
        return below_number(reach(q, w, lhs), w, 0);
    }
    Truth::Unknown
}

/// A difference that fits is above its first term just where the second is negative.
fn above_by_sign(q: &Question, w: Width, term: Operand, rest: Operand) -> Truth
    requires { AskedIn q.now × Live q.now.out.now rest }
    ensures { SaysIn q.now (Test.Int Cond.Slt w term rest) result }
{
    let Inst::Bin { rhs, .. } = def(q.out, &q.t.values, rest) else {
        return Truth::Unknown;
    };
    if is_exact(q, w, rest, BinOp::Sub, term, rhs) {
        return below_number(reach(q, w, rhs), w, 0);
    }
    Truth::Unknown
}

/// Decides `a < b`.
fn less(q: &Question, w: Width, a: Operand, b: Operand) -> Truth
    requires { AskedIn q.now × Live q.now.out.now a × Live q.now.out.now b }
    ensures { SaysIn q.now (Test.Int Cond.Slt w a b) result }
{
    if let Operand::Imm { bits } = b {
        return below_number(reach(q, w, a), w, word::low(w, bits));
    }
    if let Operand::Imm { bits } = a {
        return above_number(reach(q, w, b), w, word::low(w, bits));
    }
    let down = below_term(q, w, a, b);
    if down != Truth::Unknown {
        return down;
    }
    let up = below_term(q, w, b, a).opposite();
    if up != Truth::Unknown {
        return up;
    }
    let summed = below_by_sign(q, w, a, b);
    if summed != Truth::Unknown {
        return summed;
    }
    above_by_sign(q, w, a, b)
}

/// Whether `kept` extends the sign of the low bits of `whole`, which fits them.
fn is_kept(q: &Question, kept: Operand, whole: Operand) -> bool
    requires { AskedIn q.now × Live q.now.out.now kept × Live q.now.out.now whole }
    ensures { T result → Alike q.now Width.W64 kept whole }
{
    let Inst::Sext {
        from,
        to: Size::S64,
        src,
        ..
    } = def(q.out, &q.t.values, kept)
    else {
        return false;
    };
    let low = unextended(q.out, &q.t.values, from, reg(src));
    if from == Width::W64 || !exact::share_low(q.out, &q.t.values, from, low, whole) {
        return false;
    }
    reach(q, Width::W64, whole).fits(from)
}

/// A signed test `lhs < rhs`.
#[derive(Clone, Copy)]
struct Less {
    w: Width,
    lhs: Operand,
    rhs: Operand,
}

fn flag_of(q: &Question, x: Operand) -> Option<Less>
    requires { AskedIn q.now × Live q.now.out.now x }
    ensures { IfSome result (FlagOf q.now x) }
{
    let Inst::Set { test, .. } = def(q.out, &q.t.values, x) else {
        return None;
    };
    match test {
        Test::Int {
            cond: Cond::Slt,
            w,
            lhs,
            rhs,
        } => Some(Less { w, lhs, rhs }),
        Test::Int {
            cond: Cond::Sgt,
            w,
            lhs: rhs,
            rhs: lhs,
        } => Some(Less { w, lhs, rhs }),
        _ => None,
    }
}

/// A sum that fits is below one term just where the other is negative, and a difference that fits
/// is above its first term just where the second is negative.
fn flags_agree(q: &Question, w: Width, order: Operand, sign: Operand) -> bool
    requires { AskedIn q.now × Live q.now.out.now order × Live q.now.out.now sign }
    ensures { T result → Alike q.now w order sign }
{
    let Some(o) = flag_of(q, order) else {
        return false;
    };
    let Some(s) = flag_of(q, sign) else {
        return false;
    };
    if o.w != s.w || !same(s.rhs, imm(0)) {
        return false;
    }
    if is_exact(q, o.w, o.lhs, BinOp::Add, o.rhs, s.lhs) {
        return true;
    }
    if is_exact(q, o.w, o.lhs, BinOp::Add, s.lhs, o.rhs) {
        return true;
    }
    is_exact(q, o.w, o.rhs, BinOp::Sub, o.lhs, s.lhs)
}

/// Whether `low` is the lower word of the product.
fn is_product(q: &Question, low: Operand, a: Operand, b: Operand) -> bool
    requires { AskedIn q.now × Live q.now.out.now low }
    ensures { T result → Multiplies q.now low a b }
{
    let Inst::Bin {
        op,
        s: Size::S64,
        lhs,
        rhs,
        ..
    } = def(q.out, &q.t.values, low)
    else {
        return false;
    };
    if !same(lhs, a) {
        return false;
    }
    if let BinOp::Mul = op {
        return same(rhs, b);
    }
    let (BinOp::Shl, Operand::Imm { bits }) = (op, rhs) else {
        return false;
    };
    if bits >= 64 {
        return false;
    }
    same(imm(1 << bits), b)
}

/// The upper word of a product that fits one word repeats the sign of the lower.
fn is_sign_of_product(q: &Question, high: Operand, sign: Operand) -> bool
    requires { AskedIn q.now × Live q.now.out.now high × Live q.now.out.now sign }
    ensures { T result → Alike q.now Width.W64 high sign }
{
    let Inst::Bin {
        op: BinOp::MulHighSigned,
        s: Size::S64,
        lhs: a,
        rhs: b,
        ..
    } = def(q.out, &q.t.values, high)
    else {
        return false;
    };
    let Inst::Bin {
        op: BinOp::Sar,
        s: Size::S64,
        lhs: low,
        rhs: Operand::Imm { bits: 63 },
        ..
    } = def(q.out, &q.t.values, sign)
    else {
        return false;
    };
    let number = resolved(q.out, &q.t.values, b);
    if !is_product(q, low, a, number) {
        return false;
    }
    let (first, second) = (reach(q, Width::W64, a), reach(q, Width::W64, b));
    match exactly(BinOp::Mul, Width::W64, first, second) {
        Some(_) => true,
        None => false,
    }
}

fn are_alike(q: &Question, w: Width, a: Operand, b: Operand) -> bool
    requires { AskedIn q.now × Live q.now.out.now a × Live q.now.out.now b }
    ensures { T result → Alike q.now w a b }
{
    if w == Width::W64 && is_kept(q, a, b) {
        return true;
    }
    if w == Width::W64 && is_sign_of_product(q, a, b) {
        return true;
    }
    flags_agree(q, w, a, b)
}

fn is_least(w: Width, x: Operand) -> bool
    ensures { T result → (ρ : Regs) → cut (width w) (operand ρ x) ≡ half (width w) }
{
    match x {
        Operand::Imm { bits } => word::low(w, bits) == most(w) + 1,
        Operand::Reg { .. } => false,
    }
}

fn equal(q: &Question, w: Width, a: Operand, b: Operand) -> Truth
    requires { AskedIn q.now × Live q.now.out.now a × Live q.now.out.now b }
    ensures { SaysIn q.now (Test.Int Cond.Eq w a b) result }
{
    if are_alike(q, w, a, b) {
        return Truth::Holds;
    }
    if are_alike(q, w, b, a) {
        return Truth::Holds;
    }
    if is_least(w, b) && reach(q, w, a).below <= most(w) {
        return Truth::Fails;
    }
    Truth::Unknown
}

/// Decides `a < b` without a sign, where neither has one.
fn less_unsigned(q: &Question, w: Width, a: Operand, b: Operand) -> Truth
    requires { AskedIn q.now × Live q.now.out.now a × Live q.now.out.now b }
    ensures { SaysIn q.now (Test.Int Cond.Ult w a b) result }
{
    if w == Width::W64 {
        return Truth::Unknown;
    }
    let (first, second) = (q.t.values.known_of(a), q.t.values.known_of(b));
    let Cond::Ult = known::unsigned_if_positive(Cond::Slt, w, first, second) else {
        return Truth::Unknown;
    };
    less(q, w, a, b)
}

pub fn decide(out: &Func, t: &Tables, dom: &Dom, at: Label, test: Test) -> Truth
    requires { Asked out.now t.now dom.now at × LiveTest out.now test }
    ensures { SaysOf out.now t.now dom.now at test result }
{
    let Test::Int { cond, w, lhs, rhs } = test else {
        return Truth::Unknown;
    };
    let q = Question { out, t, dom, at };
    match cond {
        Cond::Slt => less(&q, w, lhs, rhs),
        Cond::Sge => less(&q, w, lhs, rhs).opposite(),
        Cond::Sgt => less(&q, w, rhs, lhs),
        Cond::Sle => less(&q, w, rhs, lhs).opposite(),
        Cond::Eq => equal(&q, w, lhs, rhs),
        Cond::Ne => equal(&q, w, lhs, rhs).opposite(),
        Cond::Ult => less_unsigned(&q, w, lhs, rhs),
        Cond::Uge => less_unsigned(&q, w, lhs, rhs).opposite(),
        Cond::Ugt => less_unsigned(&q, w, rhs, lhs),
        Cond::Ule => less_unsigned(&q, w, rhs, lhs).opposite(),
    }
}
