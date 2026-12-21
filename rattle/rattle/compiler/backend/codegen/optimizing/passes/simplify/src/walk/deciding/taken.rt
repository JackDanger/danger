// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A select whose test is decided where a later block reads it. The side that it takes is read in
//! its place, so the select may die, and with it a value that a loop carries for the other side
//! alone.

ghost { from Rattle.machine.specs.Sizes use width as width_bits };
ghost { from Rattle.simplify.specs.Walk.Conditions use KeptTest, LiveTest };
ghost { from Rattle.simplify.specs.Walk.Lookup use TurnedIs };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Both as Both_, Holding, Live, Valued, WalkOk, dom_of, out_of, tables_of, word_of
};
ghost { from Rattle.simplify.specs.Walk.Told.Blends use ReadsAs, SaysAt };
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from Rattle.walk_rules.specs.Lemmas.Arms.Kit use On, Zx };

use crate::values::known::Truth;
use crate::walk::bytes::fields;
use crate::walk::deciding::conditions::simplest;
use crate::walk::deciding::lookup::agrees;
use crate::walk::deciding::picked;
use crate::walk::state::{Dest, Walk};
use crate::walk::tables::values::class;
use crate::walk::words::drained;
use ids::Class;
use machine::{Size, Width};
use mid::{BinOp, Operand, Reg, Test};
use mid_func::operand::same;

fn side(w: &Walk, x: Operand) -> Operand
    requires { WalkOk w.now × Live (out_of w.now) x }
    ensures { TurnedIs (out_of w.now) (tables_of w.now) (dom_of w.now) w.now.block x result }
{
    let Operand::Reg { reg } = x else {
        return x;
    };
    if class(w.out, reg) != Class::Int || w.t.values.home[reg.id as usize].id == w.block.id {
        return x;
    }
    agrees::settled(w.out, w.t, &w.analyses.dom, w.block, x)
}

pub fn bin(w: &mut Walk, dst: Reg, op: BinOp, s: Size, a: Operand, b: Operand) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) (Dest.Reg dst)
        × Live (out_of w.old) a
        × Live (out_of w.old) b
    }
    ensures { Valued w.old w.new (Dest.Reg dst) (Both_ a b) (word_of (On s op a b)) result }
{
    let (lhs, rhs) = (side(w, a), side(w, b));
    drained::bin(w, dst, op, s, lhs, rhs)
}

pub fn zext(w: &mut Walk, dest: Dest, from: Width, src: Operand) -> Operand
    requires { WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) src }
    ensures { Valued w.old w.new dest (Holding src) (word_of (Zx (width_bits from) src)) result }
{
    let taken = side(w, src);
    fields::zext(w, dest, from, taken)
}

fn of_sides(w: &Walk, test: Test) -> Test
    requires { WalkOk w.now × LiveTest (out_of w.now) test }
    ensures { ReadsAs w.now test result }
{
    let Test::Int {
        cond,
        w: width,
        lhs: a,
        rhs: b,
    } = test
    else {
        return test;
    };
    let (lhs, rhs) = (side(w, a), side(w, b));
    if same(lhs, a) && same(rhs, b) {
        return test;
    }
    let taken = Test::Int {
        cond,
        w: width,
        lhs,
        rhs,
    };
    let simple = simplest(w.out, &w.t.values, taken);
    if simple.flipped {
        return test;
    }
    simple.test
}

pub fn decide(w: &Walk, test: Test) -> Truth
    requires { WalkOk w.now × LiveTest (out_of w.now) test }
    ensures { SaysAt w.now test result }
{
    let taken = of_sides(w, test);
    picked::split::decide(w, taken)
}

pub fn for_branch(w: &mut Walk, test: Test, is_rung: bool) -> Test
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { KeptTest w.old w.new test result }
{
    let taken = of_sides(w, test);
    picked::for_branch(w, taken, is_rung)
}
