// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Thirty-two bytes, as two vectors.

ghost { from Rattle.flat.specs.Internal.Data use Loads, SameLists, StoresAt };
ghost { from Rattle.flat.specs.Internal.Existing use AddressExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost {
  from Rattle.flat.specs.Internal.Holding use
    DatumExists, HomeExists, IsBacked, StaysListed, YieldsExisting
};
ghost {
  from Rattle.flat.specs.Internal.Operating.Vectors use
    GetsPair, IsPairHome, Joins, SetsPair, four_words, half_of, two_words, used_size, words_of
};
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from Rattle.flat.specs.Internal.Types use IsType };

use crate::data::doubles::Doubles;
use crate::data::several::{EIGHT_VECTORS, FOUR_VECTORS};
use crate::data::vectors::TWO_WORDS;
use crate::data::{Datum, Form, Lowerer, Type, memory, several, vectors};
use crate::fold::{Address, address};
use flat_ir::*;

pub const FOUR_WORDS: Type = Type {
    form: Form::Words,
    size: 2 * VECTOR_BYTES as u32,
};

/// A variable for them is a room, whose parts in use a later pass makes vector variables of. Only
/// a larger type has a room. Each half is always set whole.
pub const PAIR: Type = Type {
    form: Form::Memory,
    size: 5 * VECTOR_BYTES as u32,
};

/// The same, for four vectors.
pub const QUAD: Type = Type {
    form: Form::Memory,
    size: 6 * VECTOR_BYTES as u32,
};

#[inline(always)]
pub fn keeps_vectors(ty: Type) -> bool
    ensures { IsTrue result ↔ IsPairHome ty }
{
    ty == PAIR || ty == QUAD
}

/// The type of the values that such a variable keeps.
#[inline(always)]
pub fn kept_in(ty: Type) -> Type
    ensures { result ≡ words_of (used_size ty.size) }
{
    if ty.size == PAIR.size {
        FOUR_WORDS
    } else {
        FOUR_VECTORS
    }
}

pub fn get<level l>(l: &mut Lowerer, variable: Datum) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × HomeExists l.old variable × IsPairHome variable.ty }
    ensures meaning { GetsPair l.old l.new variable result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let from = address::address(&l.b, variable.at);
    if variable.ty == PAIR {
        return load_both(l, from);
    }
    several::load_four(l, from)
}

pub fn set<level l>(l: &mut Lowerer, variable: Datum, value: Datum)
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × HomeExists l.old variable × DatumExists l.old value }
    requires typed { IsPairHome variable.ty }
    ensures sets { SetsPair l.old l.new variable value }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if value.ty != kept_in(variable.ty) {
        l.is_supported = false;
        return;
    }
    let to = address::address(&l.b, variable.at);
    if variable.ty == PAIR {
        return store_both(l, to, value, true);
    }
    several::store_four(l, to, value, true);
}

/// The words of both, one after the other.
pub fn joined<level l>(l: &mut Lowerer, low: Datum, high: Datum) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × DatumExists l.old low × DatumExists l.old high }
    requires typed { (low.ty ≡ two_words) × (high.ty ≡ two_words) }
    ensures meaning { Joins l.old l.new low high result }
    ensures lists { SameLists l.old l.new }
    ensures exists { YieldsExisting l.old l.new result × (result.ty ≡ four_words) }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let (a, b) = (l.word(low, 0), l.word(low, 1));
    let (c, d) = (l.word(high, 0), l.word(high, 1));
    let first = l.words.push(a);
    l.words.push(b);
    l.words.push(c);
    l.words.push(d);
    FOUR_WORDS.at(first)
}

/// Of any type. One that is likely to be used whole goes into vectors, if it fills them.
#[inline(always)]
pub fn load<level l>(
    l: &mut Lowerer,
    ty: Type,
    from: Address,
    is_whole: bool,
    doubles: Doubles,
) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × IsType ty × AddressExists l.old.b from }
    ensures loads { Loads l.old l.new ty from result }
    ensures lists { SameLists l.old l.new }
    ensures exists { YieldsExisting l.old l.new result × (result.ty ≡ ty) }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if is_whole && ty == TWO_WORDS {
        vectors::load(l, from)
    } else if is_whole && ty == FOUR_WORDS {
        load_both(l, from)
    } else {
        load_other(l, ty, from, is_whole, doubles)
    }
}

#[inline(always)]
fn load_other<level l>(
    l: &mut Lowerer,
    ty: Type,
    from: Address,
    is_whole: bool,
    doubles: Doubles,
) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × IsType ty × AddressExists l.old.b from }
    ensures loads { Loads l.old l.new ty from result }
    ensures lists { SameLists l.old l.new }
    ensures exists { YieldsExisting l.old l.new result × (result.ty ≡ ty) }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if is_whole && ty == FOUR_VECTORS {
        several::load_four(l, from)
    } else if is_whole && ty == EIGHT_VECTORS {
        several::load_eight(l, from)
    } else {
        memory::load(l, ty, from, doubles)
    }
}

pub fn load_both<level l>(l: &mut Lowerer, from: Address) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × AddressExists l.old.b from }
    ensures loads { Loads l.old l.new four_words from result }
    ensures lists { SameLists l.old l.new }
    ensures exists { YieldsExisting l.old l.new result × (result.ty ≡ four_words) }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let low = vectors::load(l, from);
    let next = address::advance(&mut l.b, from, VECTOR_BYTES as u64);
    let high = vectors::load(l, next);
    joined(l, low, high)
}

/// Of any value, and at once where it has a whole vector.
#[inline(always)]
pub fn store<level l>(l: &mut Lowerer, to: Address, value: Datum)
where
    l >= 1,
    logic l
    requires { IsBacked l.old × AddressExists l.old.b to × DatumExists l.old value }
    ensures stores { StoresAt l.old l.new to value }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if value.ty == FOUR_WORDS {
        store_both(l, to, value, false);
    } else if value.ty == FOUR_VECTORS {
        several::store_four(l, to, value, false);
    } else if value.ty == EIGHT_VECTORS {
        several::store_eight(l, to, value);
    } else {
        vectors::store(l, to, value);
    }
}

pub fn store_both<level l>(l: &mut Lowerer, to: Address, value: Datum, packs: bool)
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × AddressExists l.old.b to × DatumExists l.old value }
    requires typed { value.ty ≡ four_words }
    ensures stores { StoresAt l.old l.new to value }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let (low, high) = (half(value, 0), half(value, 1));
    store_half(l, to, low, packs);
    let next = address::advance(&mut l.b, to, VECTOR_BYTES as u64);
    store_half(l, next, high, packs);
}

fn store_half<level l>(l: &mut Lowerer, to: Address, value: Datum, packs: bool)
where
    l >= 1,
    logic l
    requires { IsBacked l.old × AddressExists l.old.b to × DatumExists l.old value }
    ensures stores { StoresAt l.old l.new to value }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if packs {
        vectors::store_packed(l, to, value);
    } else {
        vectors::store(l, to, value);
    }
}

/// The first two words, or the last two.
#[inline(always)]
pub fn half(value: Datum, index: u32) -> Datum
    requires { index < 2 }
    ensures { result ≡ half_of value index }
{
    TWO_WORDS.at(value.at.saturating_add(2 * index))
}
