// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Casts between vectors of integers, and magnitudes, at once.

ghost { from Rattle.flat.specs.Internal.Existing use ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use IsBacked, StaysListedWith, YieldsExisting };
ghost {
  from Rattle.flat.specs.Internal.Operating.Casts use
    Extends, HasIntegers, IsCast, Keeps, Narrows, TakesMagnitudes, Widens, narrowed, packed_lows,
    upper
};
ghost { from Rattle.flat.specs.Internal.Operating.Long use OnOne, OnTwo };
ghost { from Rattle.flat.specs.Internal.Operating.Sides use SideExists };
ghost { from Rattle.flat.specs.Internal.Operating.Slow use DoesVector };
ghost { from Rattle.flat.specs.Internal.Operating.Vectors use two_words };
ghost { from Rattle.flat.types use lanes-tasks-Task as Task };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::data::halves::{FOUR_WORDS, joined};
use crate::data::vectors::unpacked;
use crate::data::{Datum, Form, Lowerer};
use crate::fold;
use crate::lanes::flags::is_sixteen;
use crate::lanes::floats::whole;
use crate::lanes::halving::{half, is_splat, is_thirty_two};
use crate::lanes::sides::Side;
use crate::lanes::tasks::{Each, Recipe};
use crate::lanes::{filled, highs, on_lanes};
use flat_ir::*;
use mir::{Mode, UnaryOp};

#[total]
fn has_integers(made: Side, a: Side) -> bool
    ensures { IsTrue result → HasIntegers made a }
{
    matches!(a.lane.form, Form::Signed | Form::Unsigned) && a.count == made.count
}

#[total]
fn is_cast(each: Each, made: Side, a: Side) -> bool
    ensures { IsTrue result → IsCast each made a }
{
    matches!(each, Each::Computes(Recipe::Truncates)) && has_integers(made, a)
}

/// A scalar in each lane is among them.
#[total]
pub fn keeps(each: Each, made: Side, a: Side) -> bool
    ensures { IsTrue result → Keeps each made a }
{
    is_sixteen(made) && (is_cast(each, made, a) && is_sixteen(a) || is_splat(each, made, a))
}

#[total]
pub fn widens(each: Each, made: Side, a: Side) -> bool
    ensures { IsTrue result → Widens each made a }
{
    is_cast(each, made, a) && is_thirty_two(made) && is_sixteen(a)
}

pub fn narrows(each: Each, made: Side, a: Side) -> bool
    ensures { IsTrue result → Narrows each made a }
{
    is_cast(each, made, a) && is_sixteen(made) && is_thirty_two(a) && a.value.ty == FOUR_WORDS
}

/// The processor has none for lanes of eight bytes.
#[total]
pub fn takes_magnitudes(each: Each, made: Side, a: Side) -> bool
    ensures { IsTrue result → TakesMagnitudes each made a }
{
    matches!(
        each,
        Each::Computes(Recipe::Unary(UnaryOp::Abs(Mode::Wrapping)))
    ) && has_integers(made, a)
        && is_sixteen(made)
        && is_sixteen(a)
        && a.lane.size < 8
}

pub fn keep<level l>(l: &mut Lowerer, a: Side) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × SideExists l.old a }
    ensures meaning {
        (each : _) (ty : _) (made : _) (b : _) (c : _)
        → Keeps each made a
        → DoesVector l.old l.new (Task.Builds each) ty made a b c result
    }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let vector = whole(l, a);
    unpacked(l, vector)
}

pub fn magnitudes<level l>(l: &mut Lowerer, a: Side) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × SideExists l.old a }
    ensures meaning {
        (each : _) (ty : _) (made : _) (b : _) (c : _)
        → TakesMagnitudes each made a
        → DoesVector l.old l.new (Task.Builds each) ty made a b c result
    }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let vector = whole(l, a);
    let sizes = on_lanes(l, LANE_MAGNITUDE, a.lane.width(), vector, vector);
    unpacked(l, sizes)
}

pub fn widen<level l>(l: &mut Lowerer, a: Side) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × SideExists l.old a }
    ensures meaning {
        (each : _) (ty : _) (made : _) (b : _) (c : _)
        → Widens each made a
        → DoesVector l.old l.new (Task.Builds each) ty made a b c result
    }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let low = extend(l, a, LANE_UNPACK_LOW);
    let high = extend(l, a, LANE_UNPACK_HIGH);
    joined(l, low, high)
}

/// Each lane of one half is followed by its upper part.
fn extend<level l>(l: &mut Lowerer, a: Side, code: u8) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × SideExists l.old a }
    ensures meaning { Extends l.old l.new a code result }
    ensures exists { YieldsExisting l.old l.new result × (result.ty ≡ two_words) }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let vector = whole(l, a);
    let above = upper(l, a.lane.is_signed(), a.lane.width(), vector);
    let wide = on_lanes(l, code, a.lane.width(), vector, above);
    unpacked(l, wide)
}

/// What each lane has above its bits: copies of its sign, or zeros.
fn upper<level l>(l: &mut Lowerer, is_signed: bool, width: u8, vector: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b vector }
    ensures meaning { OnOne l.old l.new result vector (upper is_signed width) }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let zero = filled(l, 0);
    if is_signed {
        on_lanes(l, LANE_GREATER, width, zero, vector)
    } else {
        zero
    }
}

pub fn narrow<level l>(l: &mut Lowerer, made: Side, a: Side) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old a × SideExists l.old made }
    requires fits { (each : _) × Narrows each made a }
    ensures meaning {
        (each : _) (ty : _) (b : _) (c : _)
        → Narrows each made a
        → DoesVector l.old l.new (Task.Builds each) ty made a b c result
    }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let low = whole(l, half(a, 0));
    let high = whole(l, half(a, 1));
    let vector = lower_parts(l, made.lane.width(), low, high);
    unpacked(l, vector)
}

/// Of lanes that are twice as wide as this.
fn lower_parts<level l>(l: &mut Lowerer, width: u8, low: Value, high: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b low × ValueExists l.old.b high }
    ensures meaning { OnTwo l.old l.new result low high (narrowed width) }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    match width {
        1 => pack(l, LANE_PACK_WORDS, 2, 0x00FF_00FF_00FF_00FF, low, high),
        2 => lower_halves(l, low, high),
        _ => {
            let early = on_lanes(l, LANE_UNPACK_LOW, 4, low, high);
            let late = on_lanes(l, LANE_UNPACK_HIGH, 4, low, high);
            on_lanes(l, LANE_UNPACK_LOW, 4, early, late)
        }
    }
}

fn lower_halves<level l>(l: &mut Lowerer, low: Value, high: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b low × ValueExists l.old.b high }
    ensures meaning { OnTwo l.old l.new result low high (narrowed 2) }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if let Some((x, y)) = highs::factors(&l.b, low, high) {
        return fold::vectors::lanes(&mut l.b, LANE_MULTIPLY_HIGH_SIGNED, 2, x, y);
    }
    pack(l, LANE_PACK_DOUBLES, 4, 0x0000_FFFF_0000_FFFF, low, high)
}

/// A pack stops at the ends of the range, so the upper parts are cleared first.
fn pack<level l>(l: &mut Lowerer, code: u8, width: u8, mask: u64, low: Value, high: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b low × ValueExists l.old.b high }
    ensures meaning { OnTwo l.old l.new result low high (packed_lows code width mask) }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let kept = filled(l, mask);
    let first = on_lanes(l, LANE_AND, width, low, kept);
    let second = on_lanes(l, LANE_AND, width, high, kept);
    on_lanes(l, code, width, first, second)
}
