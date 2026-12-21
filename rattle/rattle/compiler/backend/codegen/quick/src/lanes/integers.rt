// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operators on sixteen bytes of integers, as a part of a longer vector.

ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use IsBacked, YieldsExisting };
ghost { from Rattle.flat.specs.Internal.Operating.Integers use Fits };
ghost { from Rattle.flat.specs.Internal.Operating.Sides use SideExists };
ghost { from Rattle.flat.specs.Internal.Operating.Slow use DoesVector };
ghost {
  from Rattle.flat.types use
    lanes-tasks-Each as Each, lanes-tasks-Recipe as Recipe, lanes-tasks-Task as Task
};
ghost { from Rattle.mir.types use operator-UnaryOp as UnaryOp };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::data::vectors::unpacked;
use crate::data::{Datum, Form, Lowerer};
use crate::lanes::flags::{is_beside, is_sixteen};
use crate::lanes::floats::whole;
use crate::lanes::sides::Side;
use crate::lanes::tasks::{Each, Recipe, computes};
use crate::lanes::{compare, computed, flipped};
use mir::{BinaryOp, UnaryOp};

fn fits(made: Side, a: Side, b: Side) -> bool
    ensures { IsTrue result → Fits made a b }
{
    is_sixteen(made)
        && is_beside(a, made)
        && is_beside(b, made)
        && b.lane == a.lane
        && (a.lane.form == Form::Signed || a.lane.form == Form::Unsigned)
}

pub fn operator(each: Each, made: Side, a: Side, b: Side) -> Option<BinaryOp>
    ensures {
        IfSome result λ it. (each ≡ Each.Computes (Recipe.Binary it)) × Fits made a b
    }
{
    match each {
        Each::Computes(Recipe::Binary(it)) if fits(made, a, b) && computes(it, a.lane) => Some(it),
        _ => None,
    }
}

pub fn test(each: Each, made: Side, a: Side, b: Side) -> Option<BinaryOp>
    ensures { IfSome result λ it. (each ≡ Each.Tests (Recipe.Binary it)) × Fits made a b }
{
    match each {
        Each::Tests(Recipe::Binary(it)) if fits(made, a, b) => Some(it),
        _ => None,
    }
}

pub fn flips(each: Each, made: Side, a: Side) -> bool
    ensures { IsTrue result → (each ≡ Each.Computes (Recipe.Unary UnaryOp.Not)) × Fits made a a }
{
    matches!(each, Each::Computes(Recipe::Unary(UnaryOp::Not))) && fits(made, a, a)
}

pub fn flip<level l>(l: &mut Lowerer, a: Side) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × SideExists l.old a }
    ensures meaning {
        (ty : _) (made : _) (b : _) (c : _)
        → Fits made a a
        → DoesVector l.old l.new
            (Task.Builds (Each.Computes (Recipe.Unary UnaryOp.Not)))
            ty made a b c result
    }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let first = whole(l, a);
    let vector = flipped(l, first);
    unpacked(l, vector)
}

pub fn compute<level l>(l: &mut Lowerer, operator: BinaryOp, a: Side, b: Side) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × SideExists l.old a × SideExists l.old b }
    ensures meaning {
        (ty : _) (made : _) (c : _)
        → Fits made a b
        → DoesVector l.old l.new
            (Task.Builds (Each.Computes (Recipe.Binary operator)))
            ty made a b c result
    }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let first = whole(l, a);
    let second = whole(l, b);
    let vector = computed(l, operator, a.lane, first, second);
    unpacked(l, vector)
}

pub fn weigh<level l>(l: &mut Lowerer, operator: BinaryOp, a: Side, b: Side) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × SideExists l.old a × SideExists l.old b }
    ensures meaning {
        (ty : _) (made : _) (c : _)
        → Fits made a b
        → DoesVector l.old l.new
            (Task.Builds (Each.Tests (Recipe.Binary operator)))
            ty made a b c result
    }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let first = whole(l, a);
    let second = whole(l, b);
    let vector = compare(l, operator, a.lane, first, second);
    unpacked(l, vector)
}
