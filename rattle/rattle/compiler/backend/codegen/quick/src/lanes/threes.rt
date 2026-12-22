// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operations on three vectors of sixteen bytes at once.

ghost { from Rattle.flat.specs.Internal.Existing use ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use IsBacked, StaysListedWith, YieldsExisting };
ghost { from Rattle.flat.specs.Internal.Operating.Long use OnThree };
ghost { from Rattle.flat.specs.Internal.Operating.Sides use SideExists };
ghost { from Rattle.flat.specs.Internal.Operating.Slow use DoesVector };
ghost { from Rattle.flat.specs.Internal.Operating.Threes use AreBeside, AreFloats, fused };
ghost { from Rattle.flat.types use lanes-tasks-Each as Each, lanes-tasks-Task as Task };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::data::vectors::unpacked;
use crate::data::{Datum, Lowerer};
use crate::fold;
use crate::lanes::flags::{is_beside, is_sixteen};
use crate::lanes::floats::{fills, whole};
use crate::lanes::select;
use crate::lanes::sides::Side;
use crate::lanes::tasks::Each;
use flat_ir::*;

pub fn selects(each: Each, made: Side, a: Side, b: Side, c: Side) -> bool
    ensures { IsTrue result → (each ≡ Each.Selects) × AreBeside made a b c }
{
    matches!(each, Each::Selects)
        && is_sixteen(made)
        && is_beside(a, made)
        && is_beside(b, made)
        && is_beside(c, made)
}

pub fn fuses(each: Each, made: Side, a: Side, b: Side, c: Side) -> bool
    ensures { IsTrue result → (each ≡ Each.Fuses) × AreFloats made a b c }
{
    matches!(each, Each::Fuses) && fills(a, made) && fills(b, made) && fills(c, made)
}

pub fn select_at_once<level l>(l: &mut Lowerer, made: Side, a: Side, b: Side, c: Side) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old a × SideExists l.old b × SideExists l.old c }
    requires made { SideExists l.old made }
    ensures meaning {
        (ty : _)
        → AreBeside made a b c
        → DoesVector l.old l.new (Task.Builds Each.Selects) ty made a b c result
    }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let first = whole(l, a);
    let second = whole(l, b);
    let third = whole(l, c);
    let vector = select(l, made.lane.width(), first, second, third);
    unpacked(l, vector)
}

pub fn fuse_at_once<level l>(l: &mut Lowerer, made: Side, a: Side, b: Side, c: Side) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old a × SideExists l.old b × SideExists l.old c }
    requires made { SideExists l.old made }
    ensures meaning {
        (ty : _)
        → AreFloats made a b c
        → DoesVector l.old l.new (Task.Builds Each.Fuses) ty made a b c result
    }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let first = whole(l, a);
    let second = whole(l, b);
    let third = whole(l, c);
    let vector = fuse(l, made.lane.width(), first, second, third);
    unpacked(l, vector)
}

fn fuse<level l>(l: &mut Lowerer, width: u8, left: Value, right: Value, addend: Value) -> Value
where
    l >= 1,
    logic l
    requires {
        IsBacked l.old
        × ValueExists l.old.b left
        × ValueExists l.old.b right
        × ValueExists l.old.b addend
    }
    ensures meaning { OnThree l.old l.new result left right addend (fused width) }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if matches!(width, 4 | 8) {
        fold::vectors::mul_add(&mut l.b, width, left, right, addend)
    } else {
        l.decline()
    }
}
