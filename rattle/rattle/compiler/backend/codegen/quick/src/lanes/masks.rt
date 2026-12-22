// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Takes the top bits of a long vector's lanes, sixteen bytes at a time.

ghost { from Rattle.flat.specs.Internal.Existing use ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use IsBacked, StaysListedWith, YieldsExisting };
ghost { from Rattle.flat.specs.Internal.Operating.Tops use GivesSigns, Scales };
ghost { from Rattle.flat.specs.Internal.Operating.Sides use SideExists };
ghost { from Rattle.flat.specs.Internal.Operating.Slow use DoesScalar };
ghost { from Rattle.flat.types use lanes-tasks-Task as Task };

use crate::data::vectors::TWO_WORDS;
use crate::data::{Datum, Lowerer, WORD};
use crate::fold;
use crate::fold::arithmetic::{alu, multiply};
use crate::lanes::flags::is_sixteen;
use crate::lanes::floats::whole;
use crate::lanes::halving::{is_halved, part};
use crate::lanes::moving::each_sign;
use crate::lanes::sides::{Side, only_bit};
use crate::lanes::tops;
use flat_ir::*;

pub fn signs<level l>(l: &mut Lowerer, source: Side) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × SideExists l.old source }
    ensures meaning { DoesScalar l.old l.new Task.TakesSigns source source result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    WORD.at(of_four(l, source))
}

fn of_four<level l>(l: &mut Lowerer, side: Side) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × SideExists l.old side }
    ensures meaning { GivesSigns l.old l.new side result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if !is_halved(side, 64) {
        return of_two(l, side);
    }
    let low = of_two(l, part(side, 0));
    let high = of_two(l, part(side, 1));
    above(l, side.count / 2, low, high)
}

fn of_two<level l>(l: &mut Lowerer, side: Side) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × SideExists l.old side }
    ensures meaning { GivesSigns l.old l.new side result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if !is_halved(side, 32) {
        return of_one(l, side);
    }
    let low = of_one(l, part(side, 0));
    let high = of_one(l, part(side, 1));
    above(l, side.count / 2, low, high)
}

fn of_one<level l>(l: &mut Lowerer, side: Side) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × SideExists l.old side }
    ensures meaning { GivesSigns l.old l.new side result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if !is_sixteen(side) || side.value.ty != TWO_WORDS {
        return each_sign(l, side);
    }
    let lanes = whole(l, side);
    tops::signs(l, side.lane.width(), lanes)
}

fn above<level l>(l: &mut Lowerer, count: u32, low: Value, high: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b low × ValueExists l.old.b high × (count < 64) }
    ensures meaning { Scales l.old l.new count low high result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let scale = fold::constant(&mut l.b, only_bit(count));
    let scaled = multiply(&mut l.b, 8, high, scale);
    alu(&mut l.b, ADD, 8, low, scaled)
}
