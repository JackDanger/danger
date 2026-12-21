// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The sum of all the integers in one or two vectors, many at a time.

ghost { from Rattle.flat.specs.Internal.Data use SameLists };
ghost { from Rattle.flat.specs.Internal.Existing use ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use IsBacked, StaysListedWith, YieldsExisting };
ghost { from Rattle.flat.specs.Internal.Operating.Sides use SideExists };
ghost { from Rattle.flat.specs.Internal.Operating.Slow use DoesScalar };
ghost {
  from Rattle.flat.specs.Internal.Operating.Sums use
    AddsMoved, Fills, Fits, Gathers, IsNarrow, Shrinks, Sums, half_side, places_from, wrapping_sum
};
ghost { from Rattle.flat.types use lanes-tasks-Task as Task };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::data::halves::{FOUR_WORDS, half};
use crate::data::vectors::unpacked;
use crate::data::{Datum, Form, Lowerer};
use crate::lanes::floats::whole;
use crate::lanes::picks::pick;
use crate::lanes::sides::{Side, own_lane};
use crate::lanes::{filled, on_lanes};
use flat_ir::*;
use mir::{BinaryOp, Mode};

pub fn fits(operator: BinaryOp, start: Side, lanes: Side) -> bool
    ensures { IsTrue result → (operator ≡ wrapping_sum) × Fits start lanes }
{
    matches!(operator, BinaryOp::Add(Mode::Wrapping))
        && start.count == 0
        && start.lane == lanes.lane
        && matches!(lanes.lane.form, Form::Signed | Form::Unsigned)
        && fills(lanes)
}

fn fills(lanes: Side) -> bool
    ensures { IsTrue result → Fills lanes }
{
    match (lanes.lane.size, lanes.count) {
        (1, 16) | (2, 8) | (4, 4) => true,
        (1, 32) | (2, 16) | (4, 8) => lanes.value.ty == FOUR_WORDS,
        _ => false,
    }
}

pub fn at_once<level l>(l: &mut Lowerer, start: Side, lanes: Side) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old start × SideExists l.old lanes }
    requires fits { Fits start lanes }
    ensures meaning { DoesScalar l.old l.new (Task.Folds wrapping_sum) start lanes result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let first = whole(l, start);
    let others = in_one(l, lanes);
    let sum = summed(l, lanes.lane.width(), first, others);
    let value = unpacked(l, sum);
    own_lane(l, Side { value, ..lanes }, 0)
}

/// A vector whose lanes have the same sum.
fn in_one<level l>(l: &mut Lowerer, lanes: Side) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old lanes }
    requires fills { Fills lanes }
    ensures meaning { Shrinks l.old l.new lanes result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if lanes.count * lanes.lane.size == VECTOR_BYTES as u32 {
        return whole(l, lanes);
    }
    let low = whole(l, half_of(lanes, 0));
    let high = whole(l, half_of(lanes, 1));
    on_lanes(l, LANE_ADD, lanes.lane.width(), low, high)
}

fn half_of(lanes: Side, index: u32) -> Side
    requires { index < 2 }
    ensures { result ≡ half_side lanes index }
{
    Side {
        value: half(lanes.value, index),
        count: lanes.count / 2,
        ..lanes
    }
}

/// In the first lane.
fn summed<level l>(l: &mut Lowerer, width: u8, start: Value, lanes: Value) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b start × ValueExists l.old.b lanes }
    requires narrow { IsNarrow width }
    ensures meaning { Sums l.old l.new result width start lanes }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let total = gathered(l, width, lanes);
    on_lanes(l, LANE_ADD, width, start, total)
}

fn gathered<level l>(l: &mut Lowerer, width: u8, lanes: Value) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b lanes }
    requires narrow { IsNarrow width }
    ensures meaning { Gathers l.old l.new result width lanes }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if width == 1 {
        // Their distances from zero, added eight by eight.
        let zero = filled(l, 0);
        let halves = on_lanes(l, LANE_DISTANCES, 8, lanes, zero);
        return with_those_from(l, width, halves, 8);
    }
    let halves = with_those_from(l, width, lanes, 8);
    let quarters = with_those_from(l, width, halves, 4);
    if width == 4 {
        return quarters;
    }
    with_those_from(l, width, quarters, 2)
}

/// Adds to the first lanes those from this byte on.
fn with_those_from<level l>(l: &mut Lowerer, width: u8, lanes: Value, from: u8) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b lanes }
    ensures meaning { AddsMoved l.old l.new result width lanes from }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let moved = pick(l, 4, lanes, places_from(from));
    on_lanes(l, LANE_ADD, width, lanes, moved)
}

#[total]
fn places_from(from: u8) -> u128
    ensures { result ≡ places_from from }
{
    match from {
        8 => 0x0F0E_0D0C_0B0A_0908_0F0E_0D0C_0B0A_0908,
        4 => 0x0706_0504_0706_0504_0706_0504_0706_0504,
        _ => 0x0302_0302_0302_0302_0302_0302_0302_0302,
    }
}
