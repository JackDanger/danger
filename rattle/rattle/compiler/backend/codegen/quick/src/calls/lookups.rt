// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words of tables.

ghost { from Rattle.flat.specs.Internal.Existing use AddressExists, LabelExists, ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow, OpensOwn };
ghost {
  from Rattle.flat.specs.Internal.Holding use IsBacked, StaysListed, StaysListedWith, ValuesExist
};
ghost {
  from Rattle.flat.specs.Internal.Lines use
    FillsSlots, FindsEntry, FindsMethod, FindsMethodOfPart, FindsPart, FindsWitnessIn, LoadsSlot,
    LoadsWord, Measures, MeasuresPart, OverflowsIf, PointsToPlain, Raises, ReadsSlot, StartsTest,
    TestsEquality
};
ghost { from Rattle.flat.specs.Internal.Mir.Listing use FindsGenericMethod };
ghost { from Rattle.o3_tracking.specs.Reading.Builtins.Tables use its_align, its_size };

use crate::data::{Lowerer, listing};
use crate::fold::{Address, address, arithmetic, bytes};
use crate::{calls, fold, scalars};
use base::ItemId;
use flat_ir::*;
use limits::MAX_TERMS;
use mir::AbortKind;
use object::Symbol;
use tables::{ALIGN_LOG, CODE, FIRST_METHOD, FIRST_PART, Routine, SIZE, WITNESS};

/// How many times a call that fills a table is taken to halve its weight.
const RARELY: u32 = 3;

fn entry<level l>(l: &mut Lowerer, table: Value, offset: i32) -> Address
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b table }
    ensures meaning { FindsEntry l.old l.new table offset result }
    ensures exists { StaysListed l.old l.new × AddressExists l.new.b result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let start = address::address(&l.b, table);
    address::advance(&mut l.b, start, (offset as i64).cast_unsigned())
}

/// Starts the code that runs if the word has this value, and gives the label for its end.
fn if_equal<level l>(l: &mut Lowerer, word: Value, value: u64) -> Label
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b word }
    ensures meaning { StartsTest l.old l.new word value result }
    ensures exists { StaysListed l.old l.new × LabelExists l.new.b result }
    ensures flows { OpensOwn l.old.b l.new.b result }
{
    let done = l.b.label();
    let other = fold::constant(&mut l.b, value);
    l.b.branch(NOT_EQUAL, 8, word, other, done);
    done
}

/// MIR has no value for something that is too deep.
fn overflow_if<level l>(l: &mut Lowerer, word: Value, value: u64)
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b word }
    ensures meaning { OverflowsIf l.old l.new word value }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let done = if_equal(l, word, value);
    calls::abort(l, AbortKind::TypeOverflow);
    l.b.bind(done);
}

/// Slot 0 is filled last, so it says whether the rest are.
pub fn fill_slots<level l>(l: &mut Lowerer, id: ItemId)
where
    l >= 1,
    logic l
    requires { IsBacked l.old }
    ensures meaning { FillsSlots l.old l.new id }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let slots = scalars::symbol(l, Symbol::Shortcut(id), 0);
    let ready = cache_word(l, slots, 0);
    let done = if_equal(l, ready, 0);
    let recipe = scalars::symbol(l, Symbol::Recipe(id), 0);
    calls::routine(l, Routine::Start.symbol(), &[recipe, slots], RARELY);
    l.b.bind(done);
}

pub fn slot<level l>(l: &mut Lowerer, id: ItemId, offset: i32) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old }
    ensures meaning { LoadsSlot l.old l.new id offset result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let slots = scalars::symbol(l, Symbol::Shortcut(id), 0);
    table_word(l, slots, offset)
}

pub fn plain_descriptor<level l>(l: &mut Lowerer, id: ItemId) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old }
    ensures meaning { PointsToPlain l.old l.new id result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let code = scalars::symbol(l, Symbol::Descriptors(id), 0);
    let address = entry(l, code, -CODE);
    address::pointer(&mut l.b, address)
}

pub fn table_word<level l>(l: &mut Lowerer, table: Value, offset: i32) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b table }
    ensures meaning { LoadsWord l.old l.new table offset result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let address = entry(l, table, offset);
    address::load(&mut l.b, address, 8, false)
}

/// A word that another thread may be filling.
fn cache_word<level l>(l: &mut Lowerer, table: Value, offset: i32) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b table }
    ensures meaning { ReadsSlot l.old l.new table offset result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let address = entry(l, table, offset);
    let pointer = address::pointer(&mut l.b, address);
    l.b.push(op(Kind::Atomic, 8, ATOMIC_LOAD, 8, pointer, ANY))
}

pub fn table_part<level l>(l: &mut Lowerer, vtable: Value, index: u32) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b vtable }
    ensures meaning { FindsPart l.old l.new vtable index result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if index >= MAX_TERMS {
        return l.decline();
    }
    let part = cache_word(l, vtable, FIRST_PART + 8 * index as i32);
    overflow_if(l, part, 0);
    part
}

/// The size of the type whose table this is.
pub fn size_in<level l>(l: &mut Lowerer, table: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b table }
    ensures meaning { Measures l.old l.new table its_size result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    table_word(l, table, SIZE)
}

pub fn align_in<level l>(l: &mut Lowerer, table: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b table }
    ensures meaning { Measures l.old l.new table its_align result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let log = table_word(l, table, ALIGN_LOG);
    power_of_two(l, log)
}

/// The size of the type whose table is a part of this one.
pub fn size_of_part<level l>(l: &mut Lowerer, whole: Value, index: u32) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b whole }
    ensures meaning { MeasuresPart l.old l.new whole index its_size result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let table = table_part(l, whole, index);
    size_in(l, table)
}

pub fn align_of_part<level l>(l: &mut Lowerer, whole: Value, index: u32) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b whole }
    ensures meaning { MeasuresPart l.old l.new whole index its_align result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let table = table_part(l, whole, index);
    align_in(l, table)
}

/// A shift looks only at the low bits of its count.
fn power_of_two<level l>(l: &mut Lowerer, exponent: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b exponent }
    ensures meaning { Raises l.old l.new exponent result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let one = fold::constant(&mut l.b, 1);
    arithmetic::shift(&mut l.b, SHL, 8, one, exponent)
}

/// The table of the witness that a `dyn` points to. Each witness has just one.
pub fn witness_in<level l>(l: &mut Lowerer, vtable: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b vtable }
    ensures meaning { FindsWitnessIn l.old l.new vtable result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    table_word(l, vtable, WITNESS)
}

pub fn are_equal<level l>(l: &mut Lowerer, first: Value, second: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b first × ValueExists l.old.b second }
    ensures meaning { TestsEquality l.old l.new first second result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    bytes::compare(&mut l.b, EQUAL, 8, first, second)
}

/// The descriptor of a method that has no generic arguments of its own.
pub fn method<level l>(l: &mut Lowerer, vtable: Value, index: u32) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b vtable }
    ensures meaning { FindsMethod l.old l.new vtable index result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if index >= MAX_TERMS {
        return l.decline();
    }
    table_word(l, vtable, FIRST_METHOD - 8 * index as i32)
}

/// A routine finds or makes the descriptor of a method for these generic arguments.
pub fn generic_method<level l>(
    l: &mut Lowerer,
    vtable: Value,
    index: u32,
    tables: &[Value],
) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b vtable × ValuesExist l.old tables.now }
    ensures meaning { FindsGenericMethod l.old l.new vtable index tables.now result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if tables.len() > listing::MOST_WORDS {
        return l.decline();
    }
    let position = fold::constant(&mut l.b, index as u64);
    let count = fold::constant(&mut l.b, tables.len() as u64);
    let list = listing::list(l, tables);
    let words = [vtable, position, list, count];
    calls::routine(l, Routine::Method.symbol(), &words, 0)
}

/// The same for a method of one of the table's parts.
pub fn method_of_part<level l>(l: &mut Lowerer, whole: Value, part: u32, index: u32) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b whole }
    ensures meaning { FindsMethodOfPart l.old l.new whole part index result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let table = table_part(l, whole, part);
    method(l, table, index)
}
