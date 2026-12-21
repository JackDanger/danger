// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The step and the test of a counter of up to 32 bits, on whole words.

ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.types use Test-Type as Test };
ghost { from Rattle.simplify.specs.Rules.Counters use BelowAs, Clamps, StepsBack, StepsWithin };
ghost { from Rattle.simplify.specs.Walk.Conditions use KeptTest, LiveTest };
ghost { from Rattle.simplify.specs.Walk.Lookup use Emits };
ghost { from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_, WalkOk, out_of };
ghost { from Rattle.simplify.specs.Walk.Values use InTable, KnownIs, ValuesOk };
ghost { from Rattle.simplify.types use values-known-Known as Known };
ghost { from Rattle.walk_rules.specs.Lemmas.Widths use signed_of };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::values::eval;
use crate::walk::arith;
use crate::walk::deciding::cheaper::is_made;
use crate::walk::deciding::conditions::unextended;
use crate::walk::deciding::picked::choose;
use crate::walk::state::{Dest, Walk};
use crate::walk::tables::values::{Values, def};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Test};
use mid_func::operand::{imm, same};

const MOST: u64 = 0xffff_ffff;

const MOST_SIGNED: u64 = 0x7fff_ffff;

/// Whether the sum of the counter and `n` fits the size, which is 32 bits.
pub fn steps_within(w: &Walk, s: Size, a: Operand, n: u64) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { T result → StepsWithin w.now s a n }
{
    s == Size::S32 && w.t.is_counter(a) && n <= MOST && w.t.values.known_of(a).hi <= MOST - n
}

/// Whether `n` is a negative number of 32 bits, and the counter is at least what it takes away.
pub fn steps_back(w: &Walk, s: Size, a: Operand, n: u64) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { T result → StepsBack w.now s a n }
{
    if s != Size::S32 || !w.t.is_counter(a) || n <= MOST_SIGNED || n > MOST {
        return false;
    }
    let k = w.t.values.known_of(a);
    k.hi <= MOST && k.lo > MOST - n
}

fn is_number(v: &Values, a: Operand, n: u64) -> bool
    requires { ValuesOk v.now × InTable a }
    ensures { T result → (k : Known) × KnownIs k v.now a × (k.lo ≡ n) × (k.hi ≡ n) }
{
    let k = v.known_of(a);
    k.lo == n && k.hi == n
}

/// Whether `x` holds the low 32 bits of `a`, or 0 if they are negative.
fn clamps(out: &Func, v: &Values, x: Operand, a: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now x }
    ensures { T result → Clamps out.now v.now x a }
{
    let Inst::Select {
        test: Test::Int {
            cond: Cond::Ule,
            w: Width::W32,
            lhs,
            rhs,
        },
        yes,
        no,
        ..
    } = def(out, v, x)
    else {
        return false;
    };
    if !same(lhs, a) || !is_number(v, rhs, MOST_SIGNED) || !is_number(v, no, 0) {
        return false;
    }
    is_made(out, v, yes, BinOp::And, Size::S64, a, imm(MOST_SIGNED))
}

/// Proposes such a word, which `clamps` checks.
fn not_negative(w: &mut Walk, a: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) a }
    ensures { Emits w.old w.new (a ∷ []) (result ∷ []) }
{
    let size = arith::plain(w, Dest::Fresh, BinOp::And, Size::S64, a, imm(MOST_SIGNED));
    let fits = Test::Int {
        cond: Cond::Ule,
        w: Width::W32,
        lhs: a,
        rhs: imm(MOST_SIGNED),
    };
    choose(w, fits, size, imm(0))
}

/// The unsigned condition that asks as this one does whether the left side is below the right, in
/// 32 bits.
fn as_unsigned(cond: Cond, width: Width) -> Option<Cond>
    ensures { BelowAs cond width result }
{
    let Width::W32 = width else {
        return None;
    };
    match cond {
        Cond::Slt => Some(Cond::Ult),
        Cond::Sge => Some(Cond::Uge),
        _ => None,
    }
}

fn narrow(cond: Cond, w: Width, lhs: Operand, rhs: Operand) -> Test
    ensures { result ≡ Test.Int cond w lhs rhs }
{
    Test::Int { cond, w, lhs, rhs }
}

fn whole(cond: Cond, lhs: Operand, rhs: Operand) -> Test
    ensures { result ≡ Test.Int cond Width.W64 lhs rhs }
{
    let w = Width::W64;
    Test::Int { cond, w, lhs, rhs }
}

fn against_unsigned(
    w: &mut Walk,
    cond: Cond,
    width: Width,
    counter: Operand,
    bound: Operand,
) -> Test
    requires {
        WalkOk w.old
        × Live (out_of w.old) counter
        × Live (out_of w.old) bound
        × (signed_of cond ≡ false)
    }
    ensures { KeptTest w.old w.new (Test.Int cond width counter bound) result }
{
    if !w.t.values.known_of(counter).fits(width) {
        return narrow(cond, width, counter, bound);
    }
    let asked = unextended(w.out, &w.t.values, width, bound);
    let word = arith::zext(w, Dest::Fresh, width, bound);
    let found = unextended(w.out, &w.t.values, width, word);
    if !same(found, asked) || !w.t.values.known_of(word).fits(width) {
        return narrow(cond, width, counter, bound);
    }
    whole(cond, counter, word)
}

/// A counter that is not negative is below a bound just where it is below the clamped bound.
fn against_signed(w: &mut Walk, cond: Cond, width: Width, counter: Operand, bound: Operand) -> Test
    requires { WalkOk w.old × Live (out_of w.old) counter × Live (out_of w.old) bound }
    ensures { KeptTest w.old w.new (Test.Int cond width counter bound) result }
{
    let Some(unsigned) = as_unsigned(cond, width) else {
        return narrow(cond, width, counter, bound);
    };
    if w.t.values.known_of(counter).hi > MOST_SIGNED {
        return narrow(cond, width, counter, bound);
    }
    let word = not_negative(w, bound);
    if !clamps(w.out, &w.t.values, word, bound) {
        return narrow(cond, width, counter, bound);
    }
    whole(unsigned, counter, word)
}

/// The test of a counter, on its left, against a bound.
fn against(w: &mut Walk, cond: Cond, width: Width, counter: Operand, bound: Operand) -> Test
    requires { WalkOk w.old × Live (out_of w.old) counter × Live (out_of w.old) bound }
    ensures { KeptTest w.old w.new (Test.Int cond width counter bound) result }
{
    if eval::is_signed(cond) {
        against_signed(w, cond, width, counter, bound)
    } else {
        against_unsigned(w, cond, width, counter, bound)
    }
}

pub fn test(w: &mut Walk, test: Test) -> Test
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { KeptTest w.old w.new test result }
{
    let Test::Int {
        cond,
        w: width,
        lhs,
        rhs,
    } = test
    else {
        return test;
    };
    if w.t.is_counter(lhs) {
        against(w, cond, width, lhs, rhs)
    } else if w.t.is_counter(rhs) {
        against(w, eval::swapped(cond), width, rhs, lhs)
    } else {
        test
    }
}
