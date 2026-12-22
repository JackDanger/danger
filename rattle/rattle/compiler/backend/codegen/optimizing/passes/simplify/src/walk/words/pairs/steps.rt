// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The carry out of a sum of two words and a bit, in the forms that a test for overflow takes.

ghost { from Rattle.mid.types use Cond, Func };
ghost { from Rattle.simplify.specs.Rules.Gathering use Joins };
ghost { from Rattle.simplify.specs.Rules.Limbing use LimbRule };
ghost { from Rattle.simplify.specs.Rules.Pairs use CarryIs, FillsUp, PicksCarry, SameTest };
ghost { from Rattle.simplify.specs.Walk.Conditions use KeptTest, LiveTest };
ghost { from Rattle.simplify.specs.Walk.Conditions.FlagArms use IsBit };
ghost {
  from Rattle.simplify.specs.Walk.Told use Aimed, Live, Readable as Readable_, WalkOk, out_of
};
ghost {
  from Rattle.simplify.types use walk-state-Dest as Dest, walk-tables-values-Values as Values
};
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::arith::limbs;
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::values::{Values, def};
use crate::walk::words::pairs::{Two, carried, filling, is_sum_of};
use machine::Size;
use mid::{BinOp, Cond, Func, Inst, Operand, Reg, Test};
use mid_func::operand::{is_imm, same};
use support::word;

/// The test of a sum against one term, whichever it was written against, so that a carry has one
/// flag. It is the first term, unless a phi gives that, whose place the sum may then take.
pub fn by_one_term(out: &Func, v: &Values, test: Test) -> Test
    requires { Readable_ out.now v.now × LiveTest out.now test }
    ensures { SameTest out.now v.now test result }
{
    let Test::Int { cond, w, lhs, rhs } = test else {
        return test;
    };
    let Inst::Bin {
        op: BinOp::Add,
        s,
        lhs: first,
        rhs: last,
        ..
    } = def(out, v, lhs)
    else {
        return test;
    };
    if !asks_carry(cond) || word::width_of(s) != w || is_imm(last) {
        return test;
    }
    let is_given = matches!(def(out, v, first), Inst::Move { .. });
    if is_given && same(rhs, first) {
        let rhs = last;
        return Test::Int { cond, w, lhs, rhs };
    }
    if !is_given && same(rhs, last) {
        let rhs = first;
        return Test::Int { cond, w, lhs, rhs };
    }
    test
}

/// `a > b` of signed numbers as `b < a`, the form in which flags of overflow are read.
pub fn as_less(test: Test) -> Test
    ensures { (out : Func) (v : Values) → LiveTest out test → SameTest out v test result }
{
    match test {
        Test::Int {
            cond: Cond::Sgt,
            w,
            lhs,
            rhs,
        } if !is_imm(rhs) => Test::Int {
            cond: Cond::Slt,
            w,
            lhs: rhs,
            rhs: lhs,
        },
        _ => test,
    }
}

fn asks_carry(cond: Cond) -> bool
    ensures { T result → (cond ≡ Cond.Ult) ⊎ (cond ≡ Cond.Uge) }
{
    match cond {
        Cond::Ult | Cond::Uge => true,
        _ => false,
    }
}

/// The same for the test of a branch or a select, in the last walk.
pub fn kept_by_one_term(w: &mut Walk, test: Test) -> Test
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { KeptTest w.old w.new test result }
{
    if w.stage == Stage::Early {
        return test;
    }
    by_one_term(w.out, &w.t.values, test)
}

fn is_bit(out: &Func, v: &Values, a: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now a }
    ensures { T result → IsBit v.now a }
{
    v.known_of(a).hi <= 1
}

/// The word of the step comes with its carry, since one instruction gives both.
fn carry(w: &mut Walk, dest: Dest, terms: Two, bit: Operand) -> Option<Operand>
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) terms.x
        × Live (out_of w.old) terms.y
        × Live (out_of w.old) bit
    }
    ensures { CarryIs w.old w.new dest terms bit result }
{
    let Operand::Reg { reg: x } = terms.x else {
        return None;
    };
    let Operand::Reg { reg: y } = terms.y else {
        return None;
    };
    let Operand::Reg { reg: c } = bit else {
        return None;
    };
    if x.id <= y.id {
        return Some(limbs::carry_after(w, dest, x, y, c));
    }
    Some(limbs::carry_after(w, dest, y, x, c))
}

/// The carries of `x + y` and of that sum and a bit, as one.
fn joined(
    w: &mut Walk,
    dest: Dest,
    op: BinOp,
    s: Size,
    first: Operand,
    second: Operand,
) -> Option<Operand>
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) first
        × Live (out_of w.old) second
        × Joins op
    }
    ensures { LimbRule w.old w.new dest s op first second result }
{
    let terms = carried(w.out, &w.t.values, first)?;
    let next = carried(w.out, &w.t.values, second)?;
    if is_bit(w.out, &w.t.values, next.y) && is_sum_of(w.out, &w.t.values, next.x, terms) {
        return carry(w, dest, terms, next.y);
    }
    if is_bit(w.out, &w.t.values, next.x) && is_sum_of(w.out, &w.t.values, next.y, terms) {
        return carry(w, dest, terms, next.x);
    }
    None
}

pub fn joins(op: BinOp) -> bool
    ensures { T result → Joins op }
{
    matches!(op, BinOp::Add | BinOp::Or)
}

/// The sum or the `Or` of two such carries, in either order.
pub fn of_flags(
    w: &mut Walk,
    dest: Dest,
    op: BinOp,
    s: Size,
    a: Operand,
    b: Operand,
) -> Option<Operand>
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × Live (out_of w.old) b
    }
    ensures { LimbRule w.old w.new dest s op a b result }
{
    if w.stage == Stage::Early || !joins(op) {
        return None;
    }
    if let Some(value) = joined(w, dest, op, s, a, b) {
        return Some(value);
    }
    joined(w, dest, op, s, b, a)
}

/// Whether the terms add up to all ones just where `high` is equal to `full`.
fn fills(out: &Func, v: &Values, high: Operand, full: Operand, terms: Two) -> bool
    requires { Readable_ out.now v.now × Live out.now full }
    ensures { T result → FillsUp out.now v.now high full terms }
{
    let Some(other) = filling(out, v, full) else {
        return false;
    };
    if same(high, terms.x) && same(other, terms.y) {
        return true;
    }
    same(high, terms.y) && same(other, terms.x)
}

/// A bit where two words add up to all ones, and else the carry of their sum.
pub fn chosen(
    w: &mut Walk,
    dst: Reg,
    lhs: Operand,
    rhs: Operand,
    bit: Operand,
    no: Operand,
) -> Option<Operand>
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) (Dest.Reg dst)
        × Live (out_of w.old) lhs
        × Live (out_of w.old) rhs
        × Live (out_of w.old) bit
        × Live (out_of w.old) no
    }
    ensures { PicksCarry w.old w.new dst lhs rhs bit no result }
{
    if w.stage == Stage::Early || !is_bit(w.out, &w.t.values, bit) {
        return None;
    }
    let terms = carried(w.out, &w.t.values, no)?;
    let dest = Dest::Reg { reg: dst };
    if fills(w.out, &w.t.values, lhs, rhs, terms) {
        return carry(w, dest, terms, bit);
    }
    if fills(w.out, &w.t.values, rhs, lhs, terms) {
        return carry(w, dest, terms, bit);
    }
    None
}
