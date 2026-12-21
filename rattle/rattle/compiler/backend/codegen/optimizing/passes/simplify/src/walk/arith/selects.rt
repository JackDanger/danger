// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rewrite rules for a select.

ghost { from Rattle.mid.types use Inst, Operand };
ghost { from Rattle.simplify.specs.Rules.Pairs use ArmIs };
ghost {
  from Rattle.simplify.specs.Walk.Conditions use
    InTest, LiveTest, PastEqual, PicksEqual, PicksOrdered, Selecting
};
ghost { from Rattle.simplify.specs.Walk.Conditions.FlagArms use FlagsJoin, IsBit, OwnFlag };
ghost { from Rattle.simplify.specs.Walk.Reading use Follows };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    HeldIn, Live, Readable as Readable_, Valued, WalkOk, inst_word, out_of, values_of
};
ghost { from Rattle.simplify.specs.Walk.Values use InTable };
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::branches::spans::or_equal;
use crate::values::eval;
use crate::values::known::Truth;
use crate::walk::arith::clamps::where_held;
use crate::walk::arith::{parts_of, plain, set, sum};
use crate::walk::deciding::cheaper::says;
use crate::walk::deciding::conditions::simplest;
use crate::walk::deciding::gaps::decide;
use crate::walk::deciding::picked::{nested, sums};
use crate::walk::lanes::held_like;
use crate::walk::state::{Dest, Stage, Walk, test_held};
use crate::walk::tables::value_table::Key;
use crate::walk::tables::values::{Values, class, def, is_loaded_at, resolved};
use crate::walk::words::{above, counts, pairs};
use ids::Class;
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Reg, Test};
use mid_func::operand::{imm, reg, same, same_pair};
use support::word;

/// Whether a side of the test is loaded from an address that names `x`.
pub fn waits_for(out: &Func, v: &Values, test: Test, x: Operand) -> bool {
    match test {
        Test::Int { lhs, rhs, .. } => is_loaded_at(out, v, lhs, x) || is_loaded_at(out, v, rhs, x),
        Test::Float { .. } => false,
    }
}

/// Whether `a` is `b + 1`.
fn is_next(out: &Func, v: &Values, a: Operand, b: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now a }
    ensures { T result → Follows out.now v.now a b }
{
    let sum = parts_of(out, v, Size::S64, a);
    sum.by == 1 && same(sum.from, b)
}

/// Whether the select adds the test's outcome to `b`, so that a sum can replace it. Where the test
/// reads a load at `b`, the select stays, since it leaves the shorter chain from turn to turn.
pub fn counts(out: &Func, v: &Values, test: Test, a: Operand, b: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now a }
    ensures { T result → Follows out.now v.now a b }
{
    if waits_for(out, v, test, b) {
        return false;
    }
    is_next(out, v, a, b)
}

/// Whether the operand is known to be 0 or 1.
pub fn is_bit(v: &Values, a: Operand) -> bool
    requires { InTable a }
    ensures { T result → IsBit v.now a }
{
    v.known_of(a).hi <= 1
}

/// The operand of which the test asks whether it is not 0, if it is 0 or 1.
pub fn own_flag(v: &Values, test: Test) -> Option<Operand>
    requires { InTest test }
    ensures { OwnFlag v.now test result }
{
    let Test::Int { cond, lhs, rhs, .. } = test else {
        return None;
    };
    let Cond::Ne = cond else {
        return None;
    };
    if same(rhs, imm(0)) && is_bit(v, lhs) {
        Some(lhs)
    } else {
        None
    }
}

/// The operation on two bits that gives the select, if an arm is the flag of the test: `a || b` and
/// `a && b` come here as selects of their flags.
pub fn joins(out: &Func, v: &Values, dst: Reg, test: Test, a: Operand, b: Operand) -> Option<BinOp>
    requires {
        Readable_ out.now v.now
        × (dst.id < out.now.nregs)
        × LiveTest out.now test
        × Live out.now a
        × Live out.now b
    }
    ensures { FlagsJoin out.now v.now test a b result }
{
    if class(out, dst) != Class::Int {
        return None;
    }
    if is_bit(v, b) && says(out, v, a, test, 0) {
        return Some(BinOp::Or);
    }
    if is_bit(v, a) && says(out, v, b, test, 0) {
        return Some(BinOp::And);
    }
    None
}

fn orders_words(test: Test) -> bool {
    matches!(
        test,
        Test::Int {
            cond: Cond::Ult | Cond::Ugt,
            w: Width::W64,
            rhs: Operand::Reg { .. },
            ..
        }
    )
}

/// Whether the select is `||` of two tests that may be the carries of one step of a long sum.
fn joins_carries(out: &Func, v: &Values, test: Test, a: Operand, b: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now b }
    ensures { T result → (a ≡ Operand.Imm 1) × IsBit v.now b }
{
    if !same(a, imm(1)) || !is_bit(v, b) || !orders_words(test) {
        return false;
    }
    match def(out, v, b) {
        Inst::Set { test: second, .. } => orders_words(second),
        _ => false,
    }
}

/// Whether the test finds the two operands equal where it holds.
fn picks_equal(v: &Values, test: Test, a: Operand, b: Operand) -> bool
    requires { InTable a × InTable b }
    ensures { T result → PicksEqual v.now test a b }
{
    let Test::Int {
        cond: Cond::Eq,
        w,
        lhs,
        rhs,
    } = test
    else {
        return false;
    };
    if !same_pair(a, b, lhs, rhs) || !v.known_of(a).fits(w) {
        return false;
    }
    v.known_of(b).fits(w)
}

/// Whether the test asks if the operands differ, or if one is below the other and it is never above
/// it. Where the test fails the two are equal, so the select gives `a` either way.
fn is_ordered(v: &Values, test: Test, a: Operand, b: Operand) -> bool
    requires { InTable a × InTable b }
    ensures { T result → PicksOrdered v.now test a b }
{
    let Test::Int { cond, w, lhs, rhs } = test else {
        return false;
    };
    if !same_pair(a, b, lhs, rhs) {
        return false;
    }
    let below = v.known_of(lhs);
    let above = v.known_of(rhs);
    if !below.fits(w) || !above.fits(w) {
        return false;
    }
    match cond {
        Cond::Ne => true,
        Cond::Ult => below.hi <= above.lo,
        _ => false,
    }
}

/// The one test that a select gives, if it picks 0 or 1 where two words are equal, and else the
/// flag of a strict order.
fn past_equal(w: &Walk, dst: Reg, test: Test, a: Operand, b: Operand) -> Option<Test>
    requires { WalkOk w.now × (dst.id < (out_of w.now).nregs) × Live (out_of w.now) b }
    ensures { PastEqual (out_of w.now) (values_of w.now) test a b result }
{
    let Test::Int {
        cond: asked,
        w: width,
        lhs: x,
        rhs: y,
    } = test
    else {
        return None;
    };
    let Cond::Eq = asked else {
        return None;
    };
    let Operand::Imm { bits } = a else {
        return None;
    };
    let Inst::Set { test: order, .. } = def(w.out, &w.t.values, b) else {
        return None;
    };
    let Test::Int {
        cond,
        w: own,
        lhs,
        rhs,
    } = order
    else {
        return None;
    };
    if bits > 1 || own != width || !same_pair(lhs, rhs, x, y) || class(w.out, dst) != Class::Int {
        return None;
    }
    let wider = or_equal(cond)?;
    Some(Test::Int {
        cond: if bits == 1 { wider } else { cond },
        w: width,
        lhs,
        rhs,
    })
}

/// Whether the arm is a limit to which the select holds a number.
pub fn is_limit(test: Test, arm: Operand) -> bool {
    let (Test::Int { w, rhs, .. }, Operand::Imm { bits }) = (test, arm) else {
        return false;
    };
    match rhs {
        Operand::Imm { bits: bound } => {
            w != Width::W64 && word::low(w, bound) == word::low(w, bits)
        }
        Operand::Reg { .. } => w != Width::W64 && (bits == 0 || bits == word::mask(w)),
    }
}

/// A limit stays in the line until the last walk, where `vector` reads it.
fn held_arm(w: &mut Walk, dst: Reg, test: Test, arm: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) arm }
    ensures { HeldIn w.old w.new Dest.Fresh arm result }
{
    if w.stage == Stage::Early && is_limit(test, arm) {
        arm
    } else {
        held_like(w, dst, arm)
    }
}

/// The arm as a number, where it is a flag that the outcome of the test decides. `asked` holds
/// where the arm is taken.
fn settled(out: &Func, v: &Values, asked: Test, arm: Operand) -> Operand
    requires { Readable_ out.now v.now × LiveTest out.now asked × Live out.now arm }
    ensures { ArmIs out.now v.now asked arm result }
{
    let Test::Int { cond, w, lhs, rhs } = asked else {
        return arm;
    };
    let Inst::Set { .. } = def(out, v, arm) else {
        return arm;
    };
    if says(out, v, arm, asked, 0) {
        return imm(1);
    }
    let opposite = Test::Int {
        cond: eval::negated(cond),
        w,
        lhs,
        rhs,
    };
    if says(out, v, arm, opposite, 0) {
        return imm(0);
    }
    match (cond, w) {
        (Cond::Eq, Width::W64) if pairs::clears(out, v, lhs, rhs, arm) => imm(0),
        _ => arm,
    }
}

pub fn select(w: &mut Walk, dst: Reg, test: Test, yes: Operand, no: Operand) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × LiveTest (out_of w.old) test
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures {
        Valued w.old w.new
          (Dest.Reg dst)
          (Selecting test yes no)
          (inst_word (Inst.Select test dst yes no))
          result
    }
{
    let Test::Int {
        cond,
        w: width,
        lhs,
        rhs,
    } = test
    else {
        return choose(w, dst, test, yes, no);
    };
    let opposite = Test::Int {
        cond: eval::negated(cond),
        w: width,
        lhs,
        rhs,
    };
    let holds = settled(w.out, &w.t.values, test, yes);
    let fails = settled(w.out, &w.t.values, opposite, no);
    let first = where_held(w.out, &w.t.values, cond, width, lhs, rhs, yes);
    let second = where_held(w.out, &w.t.values, eval::negated(cond), width, lhs, rhs, no);
    let value = carry_or_choose(w, dst, test, holds, fails);
    w.narrow(value, first.join(second));
    value
}

fn carry_or_choose(w: &mut Walk, dst: Reg, test: Test, yes: Operand, no: Operand) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × LiveTest (out_of w.old) test
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures {
        Valued w.old w.new
          (Dest.Reg dst)
          (Selecting test yes no)
          (inst_word (Inst.Select test dst yes no))
          result
    }
{
    let Test::Int {
        cond: Cond::Eq,
        w: Width::W64,
        lhs,
        rhs,
    } = test
    else {
        return choose(w, dst, test, yes, no);
    };
    let Some(bit) = pairs::steps::chosen(w, dst, lhs, rhs, yes, no) else {
        return choose(w, dst, test, yes, no);
    };
    bit
}

fn choose(w: &mut Walk, dst: Reg, test: Test, yes: Operand, no: Operand) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × LiveTest (out_of w.old) test
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures {
        Valued w.old w.new
          (Dest.Reg dst)
          (Selecting test yes no)
          (inst_word (Inst.Select test dst yes no))
          result
    }
{
    let s = simplest(w.out, &w.t.values, test);
    let holds = if s.flipped { no } else { yes };
    let fails = if s.flipped { yes } else { no };
    let a = resolved(w.out, &w.t.values, holds);
    let b = resolved(w.out, &w.t.values, fails);
    if class(w.out, dst) == Class::Int {
        match decide(w.out, w.t, &w.analyses.dom, w.block, s.test) {
            Truth::Holds => return a,
            Truth::Fails => return b,
            Truth::Unknown => {}
        }
        if same(a, b) || picks_equal(&w.t.values, s.test, a, b) {
            return b;
        }
        if is_ordered(&w.t.values, s.test, a, b) {
            return a;
        }
    }
    if class(w.out, dst) == Class::Int && counts(w.out, &w.t.values, s.test, a, b) {
        let bit = set(w, Dest::Fresh, s.test);
        return plain(w, Dest::Reg { reg: dst }, BinOp::Add, Size::S64, b, bit);
    }
    if class(w.out, dst) == Class::Int && joins_carries(w.out, &w.t.values, s.test, a, b) {
        let flag = set(w, Dest::Fresh, s.test);
        return plain(w, Dest::Reg { reg: dst }, BinOp::Or, Size::S64, flag, b);
    }
    if let Some(op) = joins(w.out, &w.t.values, dst, s.test, a, b) {
        return plain(w, Dest::Reg { reg: dst }, op, Size::S64, a, b);
    }
    if let Some(order) = past_equal(w, dst, s.test, a, b) {
        return set(w, Dest::Reg { reg: dst }, order);
    }
    if let Some(shared) = sums::common(w, dst, s.test, a, b) {
        return sums::sum(w, dst, s.test, a, b, shared);
    }
    match nested::of_sides(w, s.test, a, b) {
        Some(one) => write(w, dst, one.test, one.yes, one.no),
        None => write(w, dst, s.test, a, b),
    }
}

/// The select as it stands, unless a block above holds it.
fn write(w: &mut Walk, dst: Reg, test: Test, yes: Operand, no: Operand) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × LiveTest (out_of w.old) test
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures {
        Valued w.old w.new
          (Dest.Reg dst)
          (Selecting test yes no)
          (inst_word (Inst.Select test dst yes no))
          result
    }
{
    let key = Key::Chosen { test, yes, no };
    if class(w.out, dst) == Class::Int {
        if let Some(value) = w.t.table.find(&w.analyses.dom, &key, w.block) {
            return value;
        }
    }
    let k = w.t.values.known_of(yes).join(w.t.values.known_of(no));
    let asked = test_held(w, test);
    let a = held_arm(w, dst, test, yes);
    let b = held_arm(w, dst, test, no);
    let line = Inst::Select {
        test: asked,
        dst,
        yes: a,
        no: b,
    };
    let value = w.define(line, dst, k);
    if class(w.out, dst) == Class::Int {
        w.remember(key, value);
    }
    value
}
