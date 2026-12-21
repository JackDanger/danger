// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The same, on the `arguments`.

ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost {
  from Rattle.flat.specs.Internal.Holding use
    ArgumentsExist, DatumExists, IsBacked, SpendsExisting, StaysListedWith, YieldsExisting
};
ghost { from Rattle.flat.specs.Internal.Operating.Lanes use IsSize, operand_count, result_type };
ghost {
  from Rattle.flat.specs.Internal.Operating.Listed use
    JoinsWork, SpreadsArgument, SpreadsHalves, WorksOnGiven
};
ghost { from Rattle.flat.specs.Internal.Types use HasWidth };

use crate::data::halves::{FOUR_WORDS, half, joined};
use crate::data::vectors::packed;
use crate::data::{Datum, Lowerer, Type, WORD};
use crate::fold;
use crate::fold::arithmetic::{alu, multiply};
use crate::lanes::{Work, any_vector, in_lanes};
use flat_ir::{ADD, ANY, VECTOR_BYTES, Value};

/// Takes them. The first has lanes of the first type, and the others of the second.
pub fn on_arguments<level l>(
    l: &mut Lowerer,
    work: Work,
    first: Type,
    lane: Type,
    bytes: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ArgumentsExist l.old × HasWidth first × HasWidth lane }
    requires sized { IsSize bytes }
    ensures meaning { WorksOnGiven l.old l.new bytes work first lane result }
    ensures exists { SpendsExisting l.old l.new × DatumExists l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if l.arguments.len() != operand_count(work) {
        WORD.at(l.decline())
    } else if bytes == VECTOR_BYTES as u32 {
        on_wholes(l, work, first, lane)
    } else {
        on_halves(l, work, first, lane)
    }
}

fn on_wholes<level l>(l: &mut Lowerer, work: Work, first: Type, lane: Type) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ArgumentsExist l.old × HasWidth first × HasWidth lane }
    requires counted { length l.old.arguments ≡ operand_count work }
    ensures meaning { WorksOnGiven l.old l.new 16 work first lane result }
    ensures exists { SpendsExisting l.old l.new × DatumExists l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let a = spread(l, 0, first);
    let b = spread(l, 1, lane);
    let c = spread(l, 2, lane);
    l.arguments.clear();
    any_vector(l, work, lane, a, b, c)
}

fn on_halves<level l>(l: &mut Lowerer, work: Work, first: Type, lane: Type) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ArgumentsExist l.old × HasWidth first × HasWidth lane }
    requires counted { length l.old.arguments ≡ operand_count work }
    ensures meaning { WorksOnGiven l.old l.new 32 work first lane result }
    ensures exists { SpendsExisting l.old l.new × DatumExists l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let a = spread_halves(l, 0, first);
    let b = spread_halves(l, 1, lane);
    let c = spread_halves(l, 2, lane);
    l.arguments.clear();
    let low = any_vector(l, work, lane, a.0, b.0, c.0);
    let high = any_vector(l, work, lane, a.1, b.1, c.1);
    join(l, work, lane, low, high)
}

/// What the work gives, from what it gives for each half.
fn join<level l>(l: &mut Lowerer, work: Work, lane: Type, low: Datum, high: Datum) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × DatumExists l.old low × DatumExists l.old high }
    requires typed {
        HasWidth lane × (low.ty ≡ result_type 16 work) × (high.ty ≡ result_type 16 work)
    }
    ensures meaning { JoinsWork l.old l.new work lane low high result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if let Work::TakesSigns = work {
        let scale = fold::constant(&mut l.b, 1 << (VECTOR_BYTES / lane.width()));
        let above = multiply(&mut l.b, 4, high.at, scale);
        WORD.at(alu(&mut l.b, ADD, 4, low.at, above))
    } else {
        joined(l, low, high)
    }
}

#[inline(always)]
#[total]
fn operand_count(work: Work) -> u32
    ensures { result ≡ operand_count work }
{
    match work {
        Work::Computes(_) => 2,
        Work::Tests(_) => 2,
        Work::Selects => 3,
        _ => 1,
    }
}

fn spread<level l>(l: &mut Lowerer, index: u32, lane: Type) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ArgumentsExist l.old × HasWidth lane }
    ensures meaning { SpreadsArgument l.old l.new index lane result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if index < l.arguments.len() {
        let value = l.arguments.item(index).0;
        in_lanes(l, value, lane)
    } else {
        ANY
    }
}

/// An integer is the same in both.
fn spread_halves<level l>(l: &mut Lowerer, index: u32, lane: Type) -> (Value, Value)
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ArgumentsExist l.old × HasWidth lane }
    ensures meaning { SpreadsHalves l.old l.new index lane result.0 result.1 }
    ensures exists { StaysListedWith l.old l.new result.0 × (result.1 < length l.new.b.ops) }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if index >= l.arguments.len() {
        return (ANY, ANY);
    }
    let value = l.arguments.item(index).0;
    if value.ty == FOUR_WORDS {
        let low = packed(l, half(value, 0));
        (low, packed(l, half(value, 1)))
    } else {
        let each = in_lanes(l, value, lane);
        (each, each)
    }
}
