// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A sum, difference or product of numbers of 32 bits that is taken on whole words, where it is
//! exact. Its low bits come from the operation on 32 bits, and so does the test that it fits them.

ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.types use Operand, Test-Type as Test };
ghost {
  from Rattle.simplify.specs.Rules.Exact use
    AddsOr, ByOrder, Carries, IsFlag, IsResult, LowOf, Overflows, SharesLow, Sided, Signed,
    Unsigned, result_of
};
ghost { from Rattle.simplify.specs.Rules.Ways use IsEquality };
ghost { from Rattle.simplify.specs.Walk.Conditions use KeptTest, LiveTest };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Both as Both_, Live, Readable as Readable_, Valued, WalkOk, out_of, values_of, word_of
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

pub mod checked;
mod factors;
pub mod short;

use crate::values::eval;
use crate::walk::arith;
use crate::walk::deciding::conditions::unextended;
use crate::walk::deciding::reach::is_ring;
use crate::walk::deciding::ways::is_equality;
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::values::{Values, def};
use crate::walk::words::signed::{extends, is_made_by, of_halves};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Test};
use mid_func::operand::{imm, is_imm, same};

/// The operation on 32 bits that has the low bits of a whole word.
#[derive(Clone, Copy)]
pub struct Narrow {
    pub op: BinOp,
    pub lhs: Operand,
    pub rhs: Operand,
}

impl Narrow {
    pub fn emit(self, w: &mut Walk, dest: Dest) -> Operand
        requires {
            WalkOk w.old
            × Aimed (out_of w.old) dest
            × Live (out_of w.old) self.lhs
            × Live (out_of w.old) self.rhs
        }
        ensures {
            Valued w.old w.new dest (Both_ self.lhs self.rhs) (word_of (result_of self)) result
        }
    {
        arith::plain(w, dest, self.op, Size::S32, self.lhs, self.rhs)
    }
}

fn adds_or(op: BinOp, other: BinOp) -> bool
    ensures { T result → AddsOr op other }
{
    if op == BinOp::Add {
        return true;
    }
    op == other
}

/// For a sum, difference or product of words that extend signs.
fn signed(out: &Func, v: &Values, whole: Operand) -> Option<Narrow>
    requires { Readable_ out.now v.now × Live out.now whole }
    ensures { IfSome result (Signed out.now v.now whole) }
{
    let Inst::Bin {
        op,
        s: Size::S64,
        lhs,
        rhs,
        ..
    } = def(out, v, whole)
    else {
        return None;
    };
    if !is_ring(op) {
        return None;
    }
    let Some(a) = extends(out, v, lhs) else {
        return None;
    };
    let Some(b) = extends(out, v, rhs) else {
        return None;
    };
    Some(Narrow { op, lhs: a, rhs: b })
}

/// For a sum or difference of words that fit 32 bits.
fn unsigned(out: &Func, v: &Values, whole: Operand) -> Option<Narrow>
    requires { Readable_ out.now v.now × Live out.now whole }
    ensures { IfSome result (Unsigned out.now v.now whole) }
{
    let Inst::Bin {
        op,
        s: Size::S64,
        lhs,
        rhs,
        ..
    } = def(out, v, whole)
    else {
        return None;
    };
    if !adds_or(op, BinOp::Sub) {
        return None;
    }
    if !v.known_of(lhs).fits(Width::W32) || !v.known_of(rhs).fits(Width::W32) {
        return None;
    }
    Some(Narrow {
        op,
        lhs: unextended(out, v, Width::W32, lhs),
        rhs: unextended(out, v, Width::W32, rhs),
    })
}

/// The operation whose result is the low `width` bits of `whole`. An unsigned sum waits for the last
/// walk, since gaps are read from whole words.
pub fn narrowed(w: &Walk, width: Width, whole: Operand) -> Option<Narrow>
    requires { WalkOk w.now × Live (out_of w.now) whole }
    ensures { IfSome result (LowOf (out_of w.now) (values_of w.now) width whole) }
{
    if width != Width::W32 {
        return None;
    }
    if let Some(n) = signed(w.out, &w.t.values, whole) {
        return Some(n);
    }
    if w.stage == Stage::Early {
        return None;
    }
    unsigned(w.out, &w.t.values, whole)
}

/// Whether the operation wrote `low`, with its operands in either order where that is the same.
fn is_result(out: &Func, v: &Values, low: Operand, n: Narrow) -> bool
    requires { Readable_ out.now v.now × Live out.now low }
    ensures { T result → IsResult out.now v.now low n }
{
    if is_made_by(out, v, low, n.op, Size::S32, n.lhs, n.rhs) {
        return true;
    }
    adds_or(n.op, BinOp::Mul) && is_made_by(out, v, low, n.op, Size::S32, n.rhs, n.lhs)
}

/// Whether the two have the same low bits, by their writers.
pub fn share_low(out: &Func, v: &Values, w: Width, low: Operand, whole: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now low × Live out.now whole }
    ensures { T result → SharesLow out.now v.now w low whole }
{
    if same(low, whole) {
        return true;
    }
    if w != Width::W32 {
        return false;
    }
    match signed(out, v, whole) {
        Some(n) => is_result(out, v, low, n),
        None => false,
    }
}

/// The operation whose exact result is `whole`, where `kept` is its low half with the sign extended.
fn overflowing(out: &Func, v: &Values, kept: Operand, whole: Operand) -> Option<Narrow>
    requires { Readable_ out.now v.now × Live out.now kept × Live out.now whole }
    ensures { IfSome result (Overflows out.now v.now kept whole) }
{
    if let Some(made) = factors::overflowing(out, v, kept, whole) {
        return Some(made);
    }
    let Some(low) = extends(out, v, kept) else {
        return None;
    };
    if !share_low(out, v, Width::W32, low, whole) {
        return None;
    }
    signed(out, v, whole)
}

fn int(cond: Cond, lhs: Operand, rhs: Operand) -> Test
    ensures { result ≡ Test.Int cond Width.W32 lhs rhs }
{
    let w = Width::W32;
    Test::Int { cond, w, lhs, rhs }
}

/// The condition that stands for a test for equality, where `order` holds if the two differ.
fn by_order(cond: Cond, order: Cond) -> Cond
    requires { IsEquality cond }
    ensures { ByOrder cond order result }
{
    if cond == Cond::Ne {
        order
    } else {
        eval::negated(order)
    }
}

/// A test that an unsigned sum or difference has no carry.
fn of_carry(out: &Func, v: &Values, cond: Cond, kept: Operand, whole: Operand) -> Option<Test>
    requires { Readable_ out.now v.now × Live out.now kept × Live out.now whole × IsEquality cond }
    ensures { IfSome result (Carries out.now v.now cond kept whole) }
{
    let Some(n) = unsigned(out, v, whole) else {
        return None;
    };
    if !is_result(out, v, kept, n) {
        return None;
    }
    let order = by_order(cond, Cond::Ult);
    if n.op == BinOp::Add {
        Some(int(order, kept, n.lhs))
    } else {
        Some(int(order, n.lhs, n.rhs))
    }
}

/// Whether `flag` is the flag of the test.
fn is_flag(out: &Func, v: &Values, flag: Operand, lhs: Operand, rhs: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now flag }
    ensures { T result → IsFlag out.now v.now flag lhs rhs }
{
    let Inst::Set { test, .. } = def(out, v, flag) else {
        return false;
    };
    match test {
        Test::Int {
            cond: Cond::Slt,
            w: Width::W32,
            lhs: a,
            rhs: b,
        } => same(a, lhs) && same(b, rhs),
        _ => false,
    }
}

/// The result and the first term, in the order that the test for overflow asks.
#[derive(Clone, Copy)]
struct Sides {
    lesser: Operand,
    greater: Operand,
}

fn sides_of(n: Narrow, low: Operand) -> Sides
    ensures { Sided n low result.lesser result.greater }
{
    if n.op == BinOp::Add {
        Sides {
            lesser: low,
            greater: n.lhs,
        }
    } else {
        Sides {
            lesser: n.lhs,
            greater: low,
        }
    }
}

/// A sum overflows where it is below one term and the other is not negative, or the other way
/// round. A difference does where it is above its first term.
fn of_terms(w: &mut Walk, cond: Cond, kept: Operand, whole: Operand, n: Narrow) -> Test
    requires {
        WalkOk w.old
        × Live (out_of w.old) kept
        × Live (out_of w.old) whole
        × IsEquality cond
        × Overflows (out_of w.old) (values_of w.old) kept whole n
    }
    ensures { KeptTest w.old w.new (Test.Int cond Width.W64 kept whole) result }
{
    let test = Test::Int {
        cond,
        w: Width::W64,
        lhs: kept,
        rhs: whole,
    };
    let low = n.emit(w, Dest::Fresh);
    let sides = sides_of(n, low);
    let (lesser, greater) = (sides.lesser, sides.greater);
    let order = arith::set(w, Dest::Fresh, int(Cond::Slt, lesser, greater));
    let sign = arith::set(w, Dest::Fresh, int(Cond::Slt, n.rhs, imm(0)));
    if n.op == BinOp::Mul
        || !is_result(w.out, &w.t.values, low, n)
        || !is_flag(w.out, &w.t.values, order, lesser, greater)
        || !is_flag(w.out, &w.t.values, sign, n.rhs, imm(0))
    {
        return test;
    }
    int(cond, order, sign)
}

/// The same for a sum with a number, whose sign is known.
fn of_step(w: &mut Walk, cond: Cond, kept: Operand, whole: Operand, n: Narrow, by: u64) -> Test
    requires {
        WalkOk w.old
        × Live (out_of w.old) kept
        × Live (out_of w.old) whole
        × IsEquality cond
        × Overflows (out_of w.old) (values_of w.old) kept whole n
        × (n.rhs ≡ Operand.Imm by)
    }
    ensures { KeptTest w.old w.new (Test.Int cond Width.W64 kept whole) result }
{
    let low = n.emit(w, Dest::Fresh);
    if n.op != BinOp::Add || by > u32::MAX as u64 || !is_result(w.out, &w.t.values, low, n) {
        return Test::Int {
            cond,
            w: Width::W64,
            lhs: kept,
            rhs: whole,
        };
    }
    if by <= i32::MAX as u64 {
        int(by_order(cond, Cond::Slt), low, n.lhs)
    } else {
        int(by_order(cond, Cond::Sgt), low, n.lhs)
    }
}

/// A test that an exact result fits 32 bits, in the form that selection reads from the flags of the
/// operation. It waits for the last walk, since ranges are read from the exact result.
pub fn of_overflow(w: &mut Walk, test: Test) -> Test
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { KeptTest w.old w.new test result }
{
    let Test::Int {
        cond,
        w: Width::W64,
        lhs: kept,
        rhs: whole,
    } = test
    else {
        return test;
    };
    if w.stage == Stage::Early || is_imm(whole) || !is_equality(cond) {
        return test;
    }
    let Some(n) = overflowing(w.out, &w.t.values, kept, whole) else {
        return match of_carry(w.out, &w.t.values, cond, kept, whole) {
            Some(carry) => carry,
            None => test,
        };
    };
    if n.op == BinOp::Mul {
        return of_halves(w, test, cond, n.lhs, n.rhs);
    }
    match n.rhs {
        Operand::Imm { bits } => of_step(w, cond, kept, whole, n, bits),
        Operand::Reg { .. } => of_terms(w, cond, kept, whole, n),
    }
}
