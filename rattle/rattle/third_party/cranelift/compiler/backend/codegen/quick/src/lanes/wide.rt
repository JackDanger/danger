// Modified by Anthropic, 2026-12-14

//! The order of lanes of eight bytes, which the processor has only for signed ones.

ghost { from Rattle.flat.specs.Internal.Data use SameLists };
ghost { from Rattle.flat.specs.Internal.Existing use ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use IsBacked, StaysListedWith };
ghost { from Rattle.flat.specs.Internal.Operating.Lanes use WorksWhole };
ghost { from Rattle.flat.specs.Internal.Operating.Long use OnTwo, any_order };
ghost { from Rattle.flat.specs.Internal.Types use HasWidth, is_signed };
ghost { from Rattle.flat.types use lanes-Work as Work };
ghost { from Rattle.mir.types use operator-BinaryOp as BinaryOp, operator-Mode as Mode };

use crate::data::{Form, Lowerer, Type};
use crate::lanes;
use crate::lanes::{blend, filled, on_lanes};
use flat_ir::*;

const SIGNED: Type = Type {
    form: Form::Signed,
    size: 8,
};

/// Whether the first is above the second, or, unless it is strict, the same.
pub fn ordered<level l>(
    l: &mut Lowerer,
    lane: Type,
    high: Value,
    low: Value,
    is_strict: bool,
) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b high × ValueExists l.old.b low }
    requires sized { HasWidth lane }
    ensures meaning {
        OnTwo l.old l.new result high low
          (any_order (is_signed lane.form) is_strict (min lane.size 8))
    }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if lane.is_signed() || lane.width() != 8 {
        return lanes::ordered(l, lane, high, low, is_strict);
    }
    let top = filled(l, 1 << 63);
    let first = on_lanes(l, LANE_XOR, 8, high, top);
    let second = on_lanes(l, LANE_XOR, 8, low, top);
    lanes::ordered(l, SIGNED, first, second, is_strict)
}

pub fn least<level l>(l: &mut Lowerer, lane: Type, left: Value, right: Value) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b left × ValueExists l.old.b right }
    requires sized { HasWidth lane }
    ensures meaning {
        (c : _)
        → WorksWhole l.old l.new (Work.Computes (BinaryOp.Min Mode.Strict)) lane left right c result
    }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let picks = ordered(l, lane, right, left, true);
    blend(l, picks, left, right)
}

pub fn most<level l>(l: &mut Lowerer, lane: Type, left: Value, right: Value) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b left × ValueExists l.old.b right }
    requires sized { HasWidth lane }
    ensures meaning {
        (c : _)
        → WorksWhole l.old l.new (Work.Computes (BinaryOp.Max Mode.Strict)) lane left right c result
    }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let picks = ordered(l, lane, left, right, true);
    blend(l, picks, left, right)
}
