// Modified by Anthropic, 2026-12-14

//! Products of lanes that the processor doesn't multiply.

ghost { from Rattle.flat.specs.Internal.Data use SameLists };
ghost { from Rattle.flat.specs.Internal.Existing use ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use IsBacked, StaysListedWith };
ghost { from Rattle.flat.specs.Internal.Operating.Lanes use WorksWhole };
ghost {
  from Rattle.flat.specs.Internal.Operating.Long use
    OnTwo, carried, crossed, even_products, odd_products
};
ghost { from Rattle.flat.types use lanes-Work as Work };
ghost { from Rattle.mir.types use operator-BinaryOp as BinaryOp, operator-Mode as Mode };

use crate::data::{Lowerer, Type};
use crate::lanes::shifts::at_once;
use crate::lanes::{filled, on_lanes};
use flat_ir::*;

/// From the products of their halves.
pub fn of_words<level l>(l: &mut Lowerer, lane: Type, left: Value, right: Value) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b left × ValueExists l.old.b right }
    requires sized { lane.size ≡ 8 }
    ensures meaning {
        (c : _)
        → WorksWhole l.old l.new
            (Work.Computes (BinaryOp.Mul Mode.Wrapping))
            lane left right c result
    }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let low = on_lanes(l, LANE_MULTIPLY_LONG, 8, left, right);
    let high = carried(l, left, right);
    on_lanes(l, LANE_ADD, 8, low, high)
}

fn carried<level l>(l: &mut Lowerer, left: Value, right: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b left × ValueExists l.old.b right }
    ensures meaning { OnTwo l.old l.new result left right carried }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let first = crossed(l, left, right);
    let second = crossed(l, right, left);
    let sum = on_lanes(l, LANE_ADD, 8, first, second);
    at_once(l, SHL, 8, sum, 32)
}

fn crossed<level l>(l: &mut Lowerer, left: Value, right: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b left × ValueExists l.old.b right }
    ensures meaning { OnTwo l.old l.new result left right crossed }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let upper = at_once(l, SHR, 8, left, 32);
    on_lanes(l, LANE_MULTIPLY_LONG, 8, upper, right)
}

/// From the products of pairs.
pub fn of_bytes<level l>(l: &mut Lowerer, lane: Type, left: Value, right: Value) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b left × ValueExists l.old.b right }
    requires sized { lane.size ≡ 1 }
    ensures meaning {
        (c : _)
        → WorksWhole l.old l.new
            (Work.Computes (BinaryOp.Mul Mode.Wrapping))
            lane left right c result
    }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let even = even(l, left, right);
    let odd = odd(l, left, right);
    on_lanes(l, LANE_ADD, 2, even, odd)
}

fn even<level l>(l: &mut Lowerer, left: Value, right: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b left × ValueExists l.old.b right }
    ensures meaning { OnTwo l.old l.new result left right even_products }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let product = on_lanes(l, LANE_MULTIPLY, 2, left, right);
    let low = filled(l, 0x00FF_00FF_00FF_00FF);
    on_lanes(l, LANE_AND, 2, product, low)
}

fn odd<level l>(l: &mut Lowerer, left: Value, right: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b left × ValueExists l.old.b right }
    ensures meaning { OnTwo l.old l.new result left right odd_products }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let first = at_once(l, SHR, 2, left, 8);
    let second = at_once(l, SHR, 2, right, 8);
    let product = on_lanes(l, LANE_MULTIPLY, 2, first, second);
    at_once(l, SHL, 2, product, 8)
}
