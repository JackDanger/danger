// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operations that move lanes, or take their signs.

ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost {
  from Rattle.flat.specs.Internal.Holding use
    DatumExists, IsBacked, ScalarExists, StaysListed, StaysListedWith, YieldsExisting
};
ghost { from Rattle.flat.specs.Internal.Operating.Tops use GivesSigns };
ghost {
  from Rattle.flat.specs.Internal.Operating.Moving use
    Fetches, FindsEntry, IsConstantBelow, LooksUp, TakesEither
};
ghost { from Rattle.flat.specs.Internal.Operating.Sides use SideExists, TableExists };
ghost {
  from Rattle.flat.specs.Internal.Operating.Slow use
    AddsLane, DoesScalar, DoesVector, TestsIndex, WritesBits, block_size, block_start
};
ghost { from Rattle.flat.specs.Internal.Types use Checks, HasWidth, IsType, is_float, is_scalar };
ghost { from Rattle.flat.types use lanes-tasks-Task as Task };
ghost { from Rattle.flat_ir.specs.TheConstants use BELOW, EQUAL };
ghost { from Rattle.limits.specs.TheConstants use MAX_SLOW_LANES };
ghost { from Rattle.mir.specs.Meaning use option_of };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::data::{Datum, Form, Lowerer, Type, WORD, parts};
use crate::fold;
use crate::fold::arithmetic::alu;
use crate::fold::bytes::compare;
use crate::lanes::sides::{Side, element, in_memory, lane, own_lane, pick, sign};
use flat_ir::*;
use mir::List;

pub fn add_lane(l: &mut Lowerer, made: Side, index: u32, value: Datum)
    requires { IsBacked l.old × SideExists l.old made × (index < MAX_SLOW_LANES) × DatumExists l.old value }
    ensures meaning { AddsLane l.old l.new made index value }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    l.is_supported &= value.ty.is_scalar() && value.ty.size == made.lane.size;
    parts::add_field(l, index * made.lane.size, value);
}

/// An unsigned number of the same size.
pub fn bits<level l>(l: &mut Lowerer, ty: Type, number: u64) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × HasWidth ty }
    ensures meaning { WritesBits l.old l.new ty number result }
    ensures exists { StaysListed l.old l.new × ScalarExists l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let unsigned = Type {
        form: Form::Unsigned,
        size: ty.size,
    };
    unsigned.at(fold::constant(&mut l.b, number))
}

/// Compares an integer that isn't negative with a number.
pub fn is_index<level l>(l: &mut Lowerer, index: Datum, condition: u8, number: u32) -> Value
where
    l >= 1,
    logic l
    requires {
        IsBacked l.old × ScalarExists l.old index × ((condition ≡ EQUAL) ⊎ (condition ≡ BELOW))
    }
    ensures meaning { TestsIndex l.old l.new index condition number result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let index = word_of(l, index);
    let number = fold::constant(&mut l.b, number as u64);
    compare(&mut l.b, condition, 8, index, number)
}

fn word_of(l: &mut Lowerer, index: Datum) -> Value
    requires { IsBacked l.old × ScalarExists l.old index }
    ensures meaning { Checks l.old l.new ((result ≡ index.at) × (is_float index.ty.form ≡ false)) }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if index.ty.is_float() {
        l.decline()
    } else {
        index.at
    }
}

pub fn shuffle<level l>(
    l: &mut Lowerer,
    indices: List<'_, u32>,
    ty: Type,
    made: Side,
    a: Side,
    b: Side,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old a × SideExists l.old b }
    requires made { IsType ty × SideExists l.old made }
    ensures meaning { DoesVector l.old l.new (Task.Shuffles indices) ty made a b b result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if indices.len() != made.count as usize {
        return WORD.at(l.decline());
    }
    let mut index = 0;
    for from in indices {
        let value = either(l, a, b, from);
        add_lane(l, made, index, value);
        index += 1;
    }
    parts::construct(l, ty, ANY)
}

/// The lanes of the second come after those of the first.
fn either<level l>(l: &mut Lowerer, a: Side, b: Side, from: u32) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × SideExists l.old a × SideExists l.old b }
    ensures meaning { TakesEither l.old l.new a b from result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if from < a.count {
        lane(l, a, from, Form::Unsigned)
    } else if from - a.count < b.count {
        lane(l, b, from - a.count, Form::Unsigned)
    } else {
        WORD.at(l.decline())
    }
}

pub fn swizzle<level l>(
    l: &mut Lowerer,
    block: Option<u32>,
    ty: Type,
    made: Side,
    table: Side,
    indices: Side,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old table × SideExists l.old indices }
    requires made { IsType ty × SideExists l.old made }
    ensures meaning {
        DoesVector l.old l.new (Task.Swizzles block) ty made table indices indices result
    }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let size = block_size(block, table.count);
    if size == 0 {
        return WORD.at(l.decline());
    }
    let table = in_memory(l, table);
    for index in 0..made.count {
        let value = look_up(l, block, size, table, indices, index);
        add_lane(l, made, index, value);
    }
    parts::construct(l, ty, ANY)
}

#[inline(always)]
#[total]
fn block_size(block: Option<u32>, count: u32) -> u32
    ensures { result ≡ block_size (option_of block) count }
{
    match block {
        Some(size) => size,
        None => count,
    }
}

#[inline(always)]
#[total]
fn block_start(block: Option<u32>, index: u32) -> u32
    requires { IfSome block (0 <◌) }
    ensures { result ≡ block_start (option_of block) index }
{
    match block {
        Some(size) => index / size * size,
        None => 0,
    }
}

fn look_up<level l>(
    l: &mut Lowerer,
    block: Option<u32>,
    size: u32,
    table: Side,
    indices: Side,
    index: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist {
        IsBacked l.old × TableExists l.old table × SideExists l.old indices × (index < MAX_SLOW_LANES)
    }
    requires sized { (size ≡ block_size (option_of block) table.count) × (0 < size) }
    ensures meaning { LooksUp l.old l.new block table indices index result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let wanted = own_lane(l, indices, index);
    entry(l, table, block_start(block, index), size, wanted)
}

/// One of so many lanes from the first on, or zero.
fn entry<level l>(l: &mut Lowerer, table: Side, first: u32, size: u32, wanted: Datum) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × TableExists l.old table × ScalarExists l.old wanted }
    ensures meaning { FindsEntry l.old l.new table first size wanted result }
    ensures exists { StaysListed l.old l.new × ScalarExists l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let is_inside = is_index(l, wanted, BELOW, size);
    let start = bits(l, WORD, 0);
    let wanted = WORD.at(word_of(l, wanted));
    let kept = pick(l, is_inside, wanted, start);
    let first = fold::constant(&mut l.b, first as u64);
    let place = alu(&mut l.b, ADD, 8, kept.at, first);
    let found = element(l, table, place, Form::Unsigned);
    let zero = bits(l, table.lane, 0);
    pick(l, is_inside, found, zero)
}

pub fn get<level l>(l: &mut Lowerer, a: Side, b: Side) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × SideExists l.old a × SideExists l.old b }
    ensures meaning { DoesScalar l.old l.new Task.Gets a b result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if let Some(known) = constant_below(l, b, a.count) {
        return own_lane(l, a, known);
    }
    let table = in_memory(l, a);
    fetch(l, table, b)
}

fn constant_below(l: &Lowerer, side: Side, limit: u32) -> Option<u32>
    requires { IsBacked l.now × SideExists l.now side }
    ensures { IfSome result (IsConstantBelow l.now side limit) }
{
    if side.count == 0
        && side.value.ty == side.lane
        && !side.lane.is_float()
        && let Some(known) = fold::bits(&l.b, side.value.at)
        && known < limit as u64
    {
        Some(known as u32)
    } else {
        None
    }
}

fn fetch<level l>(l: &mut Lowerer, table: Side, b: Side) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × TableExists l.old table × SideExists l.old b }
    ensures meaning { Fetches l.old l.new table b result }
    ensures scalar { IsTrue (is_scalar result.ty.form) }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let index = own_lane(l, b, 0);
    let index = word_of(l, index);
    element(l, table, index, table.lane.form)
}

/// From the last lane down.
pub fn each_sign<level l>(l: &mut Lowerer, source: Side) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × SideExists l.old source }
    ensures meaning { GivesSigns l.old l.new source result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let mut number = fold::constant(&mut l.b, 0);
    for done in 0..source.count {
        let bit = sign(l, source, source.count - 1 - done);
        let twice = alu(&mut l.b, ADD, 8, number, number);
        number = alu(&mut l.b, ADD, 8, twice, bit);
    }
    number
}
