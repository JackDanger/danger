// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests of two floats that are known to be numbers, which stand in one of three orders.

ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid.types use FloatCond, Test-Type as Test };
ghost { from Rattle.simplify.specs.Walk.Known use Says };
ghost { from Rattle.simplify.specs.Walk.Table use KeysFit, Rows, Spans, Tabled };
ghost { from Rattle.walk_theory.specs.Facts use Fact };
ghost { from Rattle.walk_theory.specs.Leaves use Decides };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::values::known::Truth;
use crate::walk::deciding::conditions::recorded;
use crate::walk::tables::value_table::Table;
use ids::Label;
use machine::Float;
use mid::{FloatCond, Reg, Test};
use mid_flow::dom::Dom;

fn is_number(t: &Table, dom: &Dom, at: Label, f: Float, x: Reg) -> bool
    requires { Tabled t.now × Spans dom.now t.now × (at.id < BLOCKS) × KeysFit t.now }
    ensures {
        T result
        → (fs : List Fact) → Rows dom.now t.now at fs
        → Decides fs (Test.Float FloatCond.Eq f x x) true
    }
{
    let (cond, lhs, rhs) = (FloatCond::Eq, x, x);
    match recorded(t, dom, at, Test::Float { cond, f, lhs, rhs }) {
        Truth::Holds => true,
        Truth::Fails | Truth::Unknown => false,
    }
}

fn is_not_below(t: &Table, dom: &Dom, at: Label, f: Float, lhs: Reg, rhs: Reg) -> bool
    requires { Tabled t.now × Spans dom.now t.now × (at.id < BLOCKS) × KeysFit t.now }
    ensures {
        T result
        → (fs : List Fact) → Rows dom.now t.now at fs
        → Decides fs (Test.Float FloatCond.Lt f lhs rhs) false
    }
{
    let cond = FloatCond::Lt;
    match recorded(t, dom, at, Test::Float { cond, f, lhs, rhs }) {
        Truth::Fails => true,
        Truth::Holds | Truth::Unknown => false,
    }
}

/// A number that is not above another is at most that one, and equal to it if it is not below.
pub fn by_order(t: &Table, dom: &Dom, at: Label, test: Test) -> Truth
    requires { Tabled t.now × Spans dom.now t.now × (at.id < BLOCKS) × KeysFit t.now }
    ensures { (fs : List Fact) → Rows dom.now t.now at fs → Says result (Decides fs test) }
{
    let Test::Float { cond, f, lhs, rhs } = test else {
        return Truth::Unknown;
    };
    if !is_not_below(t, dom, at, f, rhs, lhs) {
        return Truth::Unknown;
    }
    if !is_number(t, dom, at, f, lhs) {
        return Truth::Unknown;
    }
    if !is_number(t, dom, at, f, rhs) {
        return Truth::Unknown;
    }
    match cond {
        FloatCond::Le => Truth::Holds,
        FloatCond::Eq if is_not_below(t, dom, at, f, lhs, rhs) => Truth::Holds,
        _ => Truth::Unknown,
    }
}
