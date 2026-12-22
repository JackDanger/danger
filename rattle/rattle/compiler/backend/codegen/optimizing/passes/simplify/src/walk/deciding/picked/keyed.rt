// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Selects, one inside another, that go by two keys, as a comparison of pairs leaves. They take the
//! form that the rules for keys read: a test for equal first keys picks between the two answers.

ghost {
  from Rattle.simplify.specs.Rules.Nested use
    ByKeys, KeyedAs, KeyedHas, KeyedLive, SplitAs, TiedAs, keyed_flag
};
ghost { from Rattle.simplify.specs.Rules.Ways use Fixed };
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest };
ghost { from Rattle.simplify.specs.Walk.Told use Live, Valued, WalkOk, out_of, word_of };
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };

use crate::walk::arith::selects::is_bit;
use crate::walk::deciding::picked::nested::both;
use crate::walk::deciding::picked::numbers::are_alike;
use crate::walk::deciding::picked::pick;
use crate::walk::deciding::ways::{Way, chosen, is_equality, passes};
use crate::walk::state::Walk;
use crate::walk::tables::values::def;
use machine::Width;
use mid::{Cond, Inst, Operand, Test};
use mid_func::operand::{imm, same_pair, same_test};

/// `tie` where `equal` holds. Elsewhere the select gives `other` if its own test fails.
#[derive(Clone, Copy)]
pub struct Tied {
    pub equal: Test,
    pub tie: Operand,
    pub other: Operand,
}

fn asks_equal(test: Test) -> bool {
    match test {
        Test::Int { cond, .. } => is_equality(cond),
        Test::Float { .. } => false,
    }
}

/// Whether a select of these two values by an order wrote `x`.
fn picks_between(w: &Walk, x: Operand, a: Operand, b: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) x }
{
    match def(w.out, &w.t.values, x) {
        Inst::Select { test, yes, no, .. } => !asks_equal(test) && same_pair(yes, no, a, b),
        _ => false,
    }
}

/// For a select whose second side is a select by the opposite order.
pub fn tied(w: &Walk, test: Test, yes: Operand, no: Operand) -> Option<Tied>
    requires {
        WalkOk w.now
        × LiveTest (out_of w.now) test
        × Live (out_of w.now) yes
        × Live (out_of w.now) no
    }
    ensures { TiedAs w.now test yes no result }
{
    let Inst::Select {
        test: second,
        yes: other,
        no: tie,
        ..
    } = def(w.out, &w.t.values, no)
    else {
        return None;
    };
    let v = &w.t.values;
    let are_numbers = v.known_of(yes).is_exact() && v.known_of(other).is_exact();
    if asks_equal(test) || asks_equal(second) || v.known_of(tie).is_exact() {
        return None;
    }
    if !are_numbers && !picks_between(w, tie, yes, other) {
        return None;
    }
    let equal = both(test, false, second, false)?;
    if asks_equal(equal) {
        Some(Tied { equal, tie, other })
    } else {
        None
    }
}

/// `a` or `b`: where `test` holds, `a` if `first` does, and elsewhere `a` if `second` has the
/// outcome.
#[derive(Clone, Copy)]
pub struct Keyed {
    pub test: Test,
    pub first: Test,
    pub second: Test,
    pub outcome: bool,
    pub a: Operand,
    pub b: Operand,
}

/// For a test of equality between two selects of the same two values.
fn of_sides(w: &Walk, test: Test, yes: Operand, no: Operand) -> Option<Keyed>
    requires {
        WalkOk w.now
        × LiveTest (out_of w.now) test
        × Live (out_of w.now) yes
        × Live (out_of w.now) no
    }
    ensures { KeyedAs w.now test yes no result }
{
    let Inst::Select {
        test: first,
        yes: a,
        no: b,
        ..
    } = def(w.out, &w.t.values, yes)
    else {
        return None;
    };
    let Inst::Select {
        test: second,
        yes: held,
        no: failed,
        ..
    } = def(w.out, &w.t.values, no)
    else {
        return None;
    };
    let v = &w.t.values;
    if !asks_equal(test) || (v.known_of(a).hi <= 1 && v.known_of(b).hi <= 1) {
        return None;
    }
    let outcome = are_alike(w.out, v, held, a);
    let (as_a, as_b) = if outcome {
        (held, failed)
    } else {
        (failed, held)
    };
    if !are_alike(w.out, v, as_a, a) {
        return None;
    }
    if !are_alike(w.out, v, as_b, b) {
        return None;
    }
    Some(Keyed {
        test,
        first,
        second,
        outcome,
        a,
        b,
    })
}

/// 1 where the selects pick `a`, and else 0.
pub fn flag(w: &mut Walk, k: Keyed) -> Operand
    requires { WalkOk w.old × KeyedLive (out_of w.old) k }
    ensures { Valued w.old w.new Dest.Fresh (KeyedHas k) (word_of (keyed_flag k)) result }
{
    let held = k.outcome as u64;
    let yes = pick(w, k.first, imm(1), imm(0));
    let no = pick(w, k.second, imm(held), imm(1 - held));
    pick(w, k.test, yes, no)
}

/// A test of what a select picks: where `on` holds it says `tie`, and elsewhere `apart`.
#[derive(Clone, Copy)]
pub struct Split {
    pub on: Test,
    pub tie: Way,
    pub apart: Way,
}

fn split(w: &Walk, test: Test) -> Option<Split>
    requires { WalkOk w.now × LiveTest (out_of w.now) test }
    ensures { SplitAs w.now test result }
{
    let Test::Int {
        cond,
        w: width,
        lhs,
        rhs: Operand::Imm { bits },
    } = test
    else {
        return None;
    };
    if !is_equality(cond) {
        return None;
    }
    let v = &w.t.values;
    let Inst::Select {
        test: on,
        yes,
        no,
        ..
    } = def(w.out, v, lhs)
    else {
        return None;
    };
    if !asks_equal(on) {
        return None;
    }
    let tie = passes(w.out, v, yes, cond, width, bits);
    let apart = passes(w.out, v, no, cond, width, bits);
    Some(Split { on, tie, apart })
}

fn fixed(holds: bool) -> Way
    ensures { Fixed holds result }
{
    if holds { Way::Always } else { Way::Never }
}

/// `a` where `test` holds, if `keeps_a`, and else `b`. Elsewhere `a` just where `inner` holds.
fn by_keys(
    w: &Walk,
    test: Test,
    keeps_a: bool,
    inner: Test,
    a: Operand,
    b: Operand,
) -> Option<Keyed>
    requires { WalkOk w.now × LiveTest (out_of w.now) test × LiveTest (out_of w.now) inner }
    ensures { ByKeys w.now test keeps_a inner a b result }
{
    let outer = split(w, test)?;
    let next = split(w, inner)?;
    if !same_test(outer.on, next.on) {
        return None;
    }
    let kept = fixed(keeps_a);
    let Way::When { test: first } = chosen(outer.tie, kept, next.tie) else {
        return None;
    };
    let Way::When { test: second } = chosen(outer.apart, kept, next.apart) else {
        return None;
    };
    Some(Keyed {
        test: outer.on,
        first,
        second,
        outcome: true,
        a,
        b,
    })
}

/// For a select of 0 or 1 and a flag.
fn over_flag(w: &Walk, test: Test, yes: Operand, no: Operand) -> Option<Keyed>
    requires { WalkOk w.now × LiveTest (out_of w.now) test × Live (out_of w.now) no }
    ensures { KeyedAs w.now test yes no result }
{
    let Operand::Imm { bits } = yes else {
        return None;
    };
    if bits > 1 {
        return None;
    }
    if !is_bit(&w.t.values, no) {
        return None;
    }
    let inner = Test::Int {
        cond: Cond::Ne,
        w: Width::W64,
        lhs: no,
        rhs: imm(0),
    };
    by_keys(w, test, bits == 1, inner, imm(1), imm(0))
}

/// For two tests that each go by two keys, as those for equal and for lesser numbers of 128 bits
/// do. The first picks a value that the second may pick.
fn over_order(w: &Walk, test: Test, yes: Operand, no: Operand) -> Option<Keyed>
    requires {
        WalkOk w.now
        × LiveTest (out_of w.now) test
        × Live (out_of w.now) yes
        × Live (out_of w.now) no
    }
    ensures { KeyedAs w.now test yes no result }
{
    if let Some(keyed) = over_flag(w, test, yes, no) {
        return Some(keyed);
    }
    let Inst::Select {
        test: inner,
        yes: a,
        no: b,
        ..
    } = def(w.out, &w.t.values, no)
    else {
        return None;
    };
    if are_alike(w.out, &w.t.values, yes, a) {
        return by_keys(w, test, true, inner, a, b);
    }
    if are_alike(w.out, &w.t.values, yes, b) {
        return by_keys(w, test, false, inner, a, b);
    }
    None
}

pub fn keyed(w: &Walk, test: Test, yes: Operand, no: Operand) -> Option<Keyed>
    requires {
        WalkOk w.now
        × LiveTest (out_of w.now) test
        × Live (out_of w.now) yes
        × Live (out_of w.now) no
    }
    ensures { KeyedAs w.now test yes no result }
{
    if let Some(keyed) = of_sides(w, test, yes, no) {
        return Some(keyed);
    }
    over_order(w, test, yes, no)
}
