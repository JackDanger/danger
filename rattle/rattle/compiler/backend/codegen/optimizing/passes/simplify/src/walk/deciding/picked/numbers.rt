// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `max` and `min` take `a` where it stands in order with `b` or `b` is a NaN. Where `a` or `b` is
//! known to be no NaN, one test says so.

pub mod sizes;

ghost { from Rattle.mid.types use FloatCond, Operand, Test-Type as Test };
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest };
ghost { from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_, WalkOk, out_of };
ghost {
  from Rattle.simplify.specs.Walk.Told.Blends use
    Against, NoNan, OneWord, PicksAs, PicksByEither, ReadAlike
};
ghost { from Rattle.simplify.specs.Walk.Told.Counts use Finite };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::deciding::picked::split::{Either, either_of};
use crate::walk::state::Walk;
use crate::walk::tables::values::{Values, def};
use machine::Float;
use mid::{FloatCond, Func, Inst, Operand, Reg, Test};
use mid_func::operand::{reg, same};

/// `yes` where the test holds, and else `no`.
#[derive(Clone, Copy)]
pub struct Choice {
    pub test: Test,
    pub yes: Operand,
    pub no: Operand,
}

/// Whether the low bits of the word are no NaN.
fn is_number_word(f: Float, word: u64) -> bool
    ensures { T result → Finite f word }
{
    match f {
        Float::F32 => word & 0x7fff_ffff <= 0x7f80_0000,
        Float::F64 => word & 0x7fff_ffff_ffff_ffff <= 0x7ff0_0000_0000_0000,
    }
}

/// How many selects a float is followed through.
const MAX_DEPTH: u32 = 12;

/// Whether the float is no NaN. What a test of order or of equality took was no NaN.
fn is_number(out: &Func, v: &Values, f: Float, a: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now a }
    ensures { T result → NoNan out.now v.now f a }
{
    let mut left = a;
    for counter in 0..MAX_DEPTH + 1 {
        let k = v.known_of(left);
        if k.is_exact() {
            return is_number_word(f, k.lo);
        }
        if k.hi <= sizes::infinite(f) {
            return true;
        }
        let Inst::Select {
            test: Test::Float {
                cond,
                f: own,
                lhs,
                rhs,
            },
            yes,
            no,
            ..
        } = def(out, v, left)
        else {
            return false;
        };
        if own != f || cond == FloatCond::Ne || !(same(yes, reg(lhs)) || same(yes, reg(rhs))) {
            return false;
        }
        left = no;
    }
    false
}

/// Whether the two are one register or one number.
pub fn are_alike(out: &Func, v: &Values, a: Operand, b: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now a × Live out.now b }
    ensures { T result → ReadAlike out.now v.now a b }
{
    let (x, y) = (v.known_of(a), v.known_of(b));
    same(a, b) || (x.is_exact() && y.is_exact() && x.lo == y.lo)
}

/// Whether no other word compares equal to the number `a`: it is not 0, which has two, and neither
/// word has bits above the float's.
fn has_one_word(out: &Func, v: &Values, f: Float, a: Operand, x: Reg) -> bool
    requires { Readable_ out.now v.now × Live out.now a × Live out.now (Operand.Reg x) }
    ensures { T result → OneWord v.now f a x }
{
    let (k, other) = (v.known_of(a), v.known_of(reg(x)));
    if !k.is_exact() {
        return false;
    }
    match f {
        Float::F32 => (k.lo % (1 << 31) != 0) & (k.lo < 1 << 32) & (other.hi < 1 << 32),
        Float::F64 => k.lo % (1 << 63) != 0,
    }
}

/// One test for a choice of `a` where `x` is a NaN or `low` is below `high`, and else of `x`, on the
/// terms of `by_number`.
fn by_number_past(
    out: &Func,
    v: &Values,
    f: Float,
    x: Reg,
    low: Reg,
    high: Reg,
    a: Operand,
) -> Option<Choice>
    requires {
        Readable_ out.now v.now
        × Live out.now (Operand.Reg x)
        × Live out.now (Operand.Reg low)
        × Live out.now (Operand.Reg high)
        × Live out.now a
    }
    ensures {
        PicksByEither out.now v.now
          (Test.Float FloatCond.Ne f x x)
          (Test.Float FloatCond.Lt f low high)
          a
          (Operand.Reg x)
          result
    }
{
    let strict = by_number(out, v, f, x, low, high, a)?;
    if has_one_word(out, v, f, a, x) {
        return Some(strict);
    }
    let test = Test::Float {
        cond: FloatCond::Le,
        f,
        lhs: high,
        rhs: low,
    };
    Some(Choice { test, ..strict })
}

/// One test for a choice of `a` where `x` is a NaN or `low` is not above `high`, and else of `x`,
/// if `a` is a number and those two are `x` and a copy of `a`.
fn by_number(
    out: &Func,
    v: &Values,
    f: Float,
    x: Reg,
    low: Reg,
    high: Reg,
    a: Operand,
) -> Option<Choice>
    requires {
        Readable_ out.now v.now
        × Live out.now (Operand.Reg x)
        × Live out.now (Operand.Reg low)
        × Live out.now (Operand.Reg high)
        × Live out.now a
    }
    ensures {
        PicksByEither out.now v.now
          (Test.Float FloatCond.Ne f x x)
          (Test.Float FloatCond.Le f low high)
          a
          (Operand.Reg x)
          result
        × Against out.now v.now f x low high a result
    }
{
    let other = if low.id == x.id {
        high
    } else if high.id == x.id {
        low
    } else {
        return None;
    };
    if !are_alike(out, v, a, reg(other)) || !is_number(out, v, f, a) {
        return None;
    }
    let test = Test::Float {
        cond: FloatCond::Lt,
        f,
        lhs: high,
        rhs: low,
    };
    Some(Choice {
        test,
        yes: reg(x),
        no: a,
    })
}

/// One test for a choice of `a` where `nan` or `order` holds, and else of `b`.
fn one_test(
    out: &Func,
    v: &Values,
    nan: Test,
    order: Test,
    a: Operand,
    b: Operand,
) -> Option<Choice>
    requires {
        Readable_ out.now v.now
        × LiveTest out.now nan
        × LiveTest out.now order
        × Live out.now a
        × Live out.now b
    }
    ensures { PicksByEither out.now v.now nan order a b result }
{
    let Test::Float {
        cond: FloatCond::Ne,
        f,
        lhs: x,
        rhs: y,
    } = nan
    else {
        return None;
    };
    let Test::Float {
        cond,
        f: own,
        lhs: low,
        rhs: high,
    } = order
    else {
        return None;
    };
    if own != f || x.id != y.id || !same(b, reg(x)) {
        return None;
    }
    if is_number(out, v, f, b) {
        return Some(Choice {
            test: order,
            yes: a,
            no: b,
        });
    }
    match cond {
        FloatCond::Le => by_number(out, v, f, x, low, high, a),
        FloatCond::Lt => by_number_past(out, v, f, x, low, high, a),
        FloatCond::Eq | FloatCond::Ne => None,
    }
}

fn in_any_order(out: &Func, v: &Values, tests: Either, a: Operand, b: Operand) -> Option<Choice>
    requires {
        Readable_ out.now v.now
        × LiveTest out.now tests.first
        × LiveTest out.now tests.second
        × Live out.now a
        × Live out.now b
    }
    ensures { PicksByEither out.now v.now tests.first tests.second a b result }
{
    match one_test(out, v, tests.first, tests.second, a, b) {
        Some(found) => Some(found),
        None => one_test(out, v, tests.second, tests.first, a, b),
    }
}

/// The same choice by one test, if it goes by two: joined in a flag, or as a select within a
/// select.
pub fn shorter(w: &Walk, test: Test, yes: Operand, no: Operand) -> Option<Choice>
    requires {
        WalkOk w.now
        × LiveTest (out_of w.now) test
        × Live (out_of w.now) yes
        × Live (out_of w.now) no
    }
    ensures { PicksAs w.now test yes no result }
{
    if let Some(tests) = either_of(w, test) {
        return in_any_order(w.out, &w.t.values, tests, yes, no);
    }
    let Inst::Select {
        test: second,
        yes: kept,
        no: other,
        ..
    } = def(w.out, &w.t.values, no)
    else {
        return None;
    };
    if !are_alike(w.out, &w.t.values, kept, yes) {
        return None;
    }
    let tests = Either {
        first: test,
        second,
    };
    in_any_order(w.out, &w.t.values, tests, yes, other)
}
