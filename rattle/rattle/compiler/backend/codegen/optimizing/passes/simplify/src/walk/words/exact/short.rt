// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A test that a signed sum or difference of 8 or 16 bits fits. With both terms shifted to the top
//! of 32 bits, selection reads it from the flags of the operation.

ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.types use BinOp, Test-Type as Test };
ghost {
  from Rattle.simplify.specs.Rules.Exact use
    AddsOr, Alike, Asks, Gives, IsShort, Orders, Raises, shift_of
};
ghost { from Rattle.simplify.specs.Rules.Ways use IsEquality };
ghost { from Rattle.simplify.specs.Walk.Conditions use KeptTest, LiveTest };
ghost {
  from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_, WalkOk, out_of, values_of
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use super::{Narrow, int, is_flag, is_result, sides_of};
use crate::walk::arith;
use crate::walk::deciding::conditions::unextended;
use crate::walk::deciding::ways::is_equality;
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::values::{Values, def};
use crate::walk::words::signed::is_made_by;
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Test};
use mid_func::operand::{imm, is_imm, same};

/// `low` is below `high`, as signed numbers.
#[derive(Clone, Copy)]
pub struct Less {
    w: Width,
    low: Operand,
    high: Operand,
}

#[derive(Clone, Copy)]
pub struct Short {
    op: BinOp,
    w: Width,
    lhs: Operand,
    rhs: Operand,
}

fn less(out: &Func, v: &Values, flag: Operand) -> Option<Less>
    requires { Readable_ out.now v.now × Live out.now flag }
    ensures { IfSome result (Orders out.now v.now flag) }
{
    let Inst::Set { test, .. } = def(out, v, flag) else {
        return None;
    };
    match test {
        Test::Int {
            cond: Cond::Slt,
            w,
            lhs: low,
            rhs: high,
        } => Some(Less { w, low, high }),
        Test::Int {
            cond: Cond::Sgt,
            w,
            lhs: high,
            rhs: low,
        } => Some(Less { w, low, high }),
        _ => None,
    }
}

fn is_short(w: Width) -> bool
    ensures { T result → IsShort w }
{
    matches!(w, Width::W8 | Width::W16)
}

fn shift_of(w: Width) -> u64
    ensures { result ≡ shift_of w }
{
    match w {
        Width::W8 => 24,
        _ => 16,
    }
}

fn are_alike(out: &Func, v: &Values, w: Width, a: Operand, b: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now a × Live out.now b }
    ensures { T result → Alike out.now v.now w a b }
{
    same(unextended(out, v, w, a), unextended(out, v, w, b))
}

type Pair = (Operand, Operand);

fn pair_up(out: &Func, v: &Values, w: Width, a: Pair, b: Pair) -> bool
    requires {
        Readable_ out.now v.now
        × Live out.now a.0
        × Live out.now a.1
        × Live out.now b.0
        × Live out.now b.1
    }
    ensures { T result → Alike out.now v.now w a.0 b.0 × Alike out.now v.now w a.1 b.1 }
{
    are_alike(out, v, w, a.0, b.0) && are_alike(out, v, w, a.1, b.1)
}

/// Whether the low bits of `x` are those of the operation.
fn gives(out: &Func, v: &Values, x: Operand, n: Short) -> bool
    requires {
        Readable_ out.now v.now
        × Live out.now x
        × Live out.now n.lhs
        × Live out.now n.rhs
        × IsShort n.w
        × AddsOr n.op BinOp.Sub
    }
    ensures { T result → Gives out.now v.now x n }
{
    let Inst::Bin { op, lhs, rhs, .. } = def(out, v, x) else {
        return false;
    };
    if op != n.op {
        return false;
    }
    if pair_up(out, v, n.w, (lhs, rhs), (n.lhs, n.rhs)) {
        return true;
    }
    if op != BinOp::Add {
        return false;
    }
    pair_up(out, v, n.w, (lhs, rhs), (n.rhs, n.lhs))
}

/// The operation that overflows just where the flags differ.
fn asked(out: &Func, v: &Values, order: Operand, sign: Operand) -> Option<Short>
    requires { Readable_ out.now v.now × Live out.now order × Live out.now sign }
    ensures { IfSome result (Asks out.now v.now order sign) }
{
    let (first, second) = (less(out, v, order)?, less(out, v, sign)?);
    let (w, rhs) = (first.w, second.low);
    if !is_short(w) || second.w != w || !same(second.high, imm(0)) {
        return None;
    }
    let (op, lhs) = (BinOp::Add, first.high);
    let sum = Short { op, w, lhs, rhs };
    if gives(out, v, first.low, sum) {
        return Some(sum);
    }
    let (op, lhs) = (BinOp::Sub, first.low);
    let rest = Short { op, w, lhs, rhs };
    if gives(out, v, first.high, rest) {
        return Some(rest);
    }
    None
}

fn raises(out: &Func, v: &Values, wide: Narrow, n: Short) -> bool
    requires { Readable_ out.now v.now × Live out.now wide.lhs × Live out.now wide.rhs }
    ensures { T result → Raises out.now v.now wide n }
{
    let by = imm(shift_of(n.w));
    is_made_by(out, v, wide.lhs, BinOp::Shl, Size::S32, n.lhs, by)
        && is_made_by(out, v, wide.rhs, BinOp::Shl, Size::S32, n.rhs, by)
}

fn raised(w: &mut Walk, test: Test, cond: Cond, order: Operand, sign: Operand, n: Short) -> Test
    requires {
        WalkOk w.old
        × LiveTest (out_of w.old) test
        × IsEquality cond
        × Asks (out_of w.old) (values_of w.old) order sign n
        × ((u : Width) × ((test ≡ Test.Int cond u order sign)
              ⊎ (test ≡ Test.Int cond u sign order)))
    }
    ensures { KeptTest w.old w.new test result }
{
    // Only the contract reads them.
    let _ = (order, sign);
    let by = imm(shift_of(n.w));
    let lhs = arith::plain(w, Dest::Fresh, BinOp::Shl, Size::S32, n.lhs, by);
    let rhs = arith::plain(w, Dest::Fresh, BinOp::Shl, Size::S32, n.rhs, by);
    let wide = Narrow { op: n.op, lhs, rhs };
    let low = wide.emit(w, Dest::Fresh);
    let sides = sides_of(wide, low);
    let (lesser, greater) = (sides.lesser, sides.greater);
    let below = arith::set(w, Dest::Fresh, int(Cond::Slt, lesser, greater));
    let minus = arith::set(w, Dest::Fresh, int(Cond::Slt, rhs, imm(0)));
    // Selection joins only these very lines, so a form that was folded is of no use.
    if !raises(w.out, &w.t.values, wide, n)
        || !is_result(w.out, &w.t.values, low, wide)
        || !is_flag(w.out, &w.t.values, below, lesser, greater)
        || !is_flag(w.out, &w.t.values, minus, rhs, imm(0))
    {
        return test;
    }
    int(cond, below, minus)
}

/// It waits for the last walk, since lanes and ranges read the short form.
pub fn of_overflow(w: &mut Walk, test: Test) -> Test
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { KeptTest w.old w.new test result }
{
    let Test::Int { cond, lhs, rhs, .. } = test else {
        return test;
    };
    if w.stage == Stage::Early || is_imm(rhs) || !is_equality(cond) {
        return test;
    }
    if let Some(n) = asked(w.out, &w.t.values, lhs, rhs) {
        return raised(w, test, cond, lhs, rhs, n);
    }
    match asked(w.out, &w.t.values, rhs, lhs) {
        Some(n) => raised(w, test, cond, rhs, lhs, n),
        None => test,
    }
}
