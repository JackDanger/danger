// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The two carries of one limb of a long sum, or the two borrows of a difference, are never both 1.

ghost {
  from Rattle.simplify.specs.Rules.Carrying use
    Apart as Apart_, Below as Below_, CarryOf, JoinedFlags, MadeBy, SignIs
};
ghost { from Rattle.simplify.specs.Rules.Gathering use Joins };
ghost { from Rattle.simplify.specs.Walk.Conditions.FlagArms use IsBit };
ghost { from Rattle.simplify.specs.Walk.Told use Aimed, Live, WalkOk, out_of, values_of };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::values::known;
use crate::walk::arith;
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::values::{def, resolved};
use machine::{Size, Width};
use mid::{BinOp, Cond, Inst, Operand, Test};
use mid_func::operand::{imm, same};

/// Two operands, of a test or of an operation.
#[derive(Clone, Copy)]
struct Two {
    lhs: Operand,
    rhs: Operand,
}

/// Whether the word is known to be 0 or 1.
fn is_bit(w: &Walk, x: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) x }
    ensures { T result → IsBit (values_of w.now) x }
{
    w.t.values.known_of(x).hi <= 1
}

/// The words of which the flag says that the first is below the second.
fn below(w: &Walk, flag: Operand) -> Option<Two>
    requires { WalkOk w.now × Live (out_of w.now) flag }
    ensures { Below_ (out_of w.now) (values_of w.now) flag result }
{
    match def(w.out, &w.t.values, flag) {
        Inst::Set {
            test: Test::Int {
                cond: Cond::Ult,
                w: Width::W64,
                lhs,
                rhs,
            },
            ..
        } => Some(Two { lhs, rhs }),
        _ => None,
    }
}

fn made_by(w: &Walk, op: BinOp, x: Operand) -> Option<Two>
    requires { WalkOk w.now × Live (out_of w.now) x }
    ensures { MadeBy (out_of w.now) (values_of w.now) op x result }
{
    match def(w.out, &w.t.values, x) {
        Inst::Bin {
            op: own,
            s: Size::S64,
            lhs,
            rhs,
            ..
        } if own == op => Some(Two { lhs, rhs }),
        _ => None,
    }
}

/// The sum whose carry the flag is.
fn carry_of(w: &Walk, flag: Operand) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) flag }
    ensures { CarryOf (out_of w.now) (values_of w.now) flag result }
{
    let test = below(w, flag)?;
    let sum = made_by(w, BinOp::Add, test.lhs)?;
    if same(test.rhs, sum.lhs) || same(test.rhs, sum.rhs) {
        Some(test.lhs)
    } else {
        None
    }
}

/// A sum that wraps is below the greatest word, so one more does not wrap.
fn adds_on(w: &Walk, first: Operand, second: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) first × Live (out_of w.now) second }
    ensures { T result → Apart_ (out_of w.now) (values_of w.now) first second }
{
    let Some(t) = carry_of(w, first) else {
        return false;
    };
    let Some(s) = carry_of(w, second) else {
        return false;
    };
    let Some(sum) = made_by(w, BinOp::Add, s) else {
        return false;
    };
    (same(sum.lhs, t) && is_bit(w, sum.rhs)) || (same(sum.rhs, t) && is_bit(w, sum.lhs))
}

/// A word and a bit wrap to 0, which nothing is below.
fn takes_sum(w: &Walk, first: Operand, second: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) first × Live (out_of w.now) second }
    ensures { T result → Apart_ (out_of w.now) (values_of w.now) first second }
{
    let Some(u) = carry_of(w, first) else {
        return false;
    };
    let Some(sum) = made_by(w, BinOp::Add, u) else {
        return false;
    };
    let Some(test) = below(w, second) else {
        return false;
    };
    same(test.rhs, u) && (is_bit(w, sum.lhs) || is_bit(w, sum.rhs))
}

/// A difference that wraps is not 0, so it is not below a bit.
fn takes_on(w: &Walk, first: Operand, second: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) first × Live (out_of w.now) second }
    ensures { T result → Apart_ (out_of w.now) (values_of w.now) first second }
{
    let Some(x) = below(w, first) else {
        return false;
    };
    let Some(y) = below(w, second) else {
        return false;
    };
    let Some(d) = made_by(w, BinOp::Sub, y.lhs) else {
        return false;
    };
    same(d.lhs, x.lhs) && same(d.rhs, x.rhs) && is_bit(w, y.rhs)
}

/// Whether `second` is the carry of the step after `first`, so the two are never both 1.
fn follows(w: &Walk, first: Operand, second: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) first × Live (out_of w.now) second }
    ensures { T result → Apart_ (out_of w.now) (values_of w.now) first second }
{
    adds_on(w, first, second) || takes_sum(w, first, second) || takes_on(w, first, second)
}

/// `a op b` as a sum that is a bit, for a sum or an `Or` of two such flags. `adc` adds a flag with
/// no register. An `Or` waits for the last walk, so that the rules for flags in the early walks
/// still see it.
pub fn joined(
    w: &mut Walk,
    dest: Dest,
    op: BinOp,
    s: Size,
    a: Operand,
    b: Operand,
) -> Option<Operand>
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) a
        × Live (out_of w.old) b
        × Joins op
    }
    ensures { JoinedFlags w.old w.new dest op s a b result }
{
    let is_due = op == BinOp::Add || (op == BinOp::Or && w.stage == Stage::Last);
    if !is_due || !(follows(w, a, b) || follows(w, b, a)) {
        return None;
    }
    let sum = arith::plain(w, dest, BinOp::Add, s, a, b);
    w.narrow(sum, known::range(0, 1));
    Some(sum)
}

/// The top bit of `0 - x - y` or of `0 - x`, for bits.
pub fn sign_of(w: &mut Walk, dest: Dest, a: Operand) -> Option<Operand>
    requires { WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a }
    ensures { SignIs w.old w.new dest a result }
{
    let last = made_by(w, BinOp::Sub, a)?;
    if !is_bit(w, last.rhs) {
        return None;
    }
    if same(resolved(w.out, &w.t.values, last.lhs), imm(0)) {
        return Some(arith::zext(w, dest, Width::W64, last.rhs));
    }
    let first = made_by(w, BinOp::Sub, last.lhs)?;
    if !is_bit(w, first.rhs) || !same(resolved(w.out, &w.t.values, first.lhs), imm(0)) {
        return None;
    }
    Some(arith::plain(w, dest, BinOp::Or, Size::S64, first.rhs, last.rhs))
}
