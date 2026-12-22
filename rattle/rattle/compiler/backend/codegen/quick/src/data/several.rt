// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values of four or eight vectors, as two halves.

ghost { from Rattle.flat.specs.Internal.Data use Loads, SameLists, StoresAt };
ghost { from Rattle.flat.specs.Internal.Existing use AddressExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost {
  from Rattle.flat.specs.Internal.Holding use DatumExists, IsBacked, StaysListed, YieldsExisting
};
ghost { from Rattle.flat.specs.Internal.Operating.Vectors use JoinsAt, part_of, words_of };

use crate::data::halves::{load_both, store_both};
use crate::data::{Datum, Form, Lowerer, Type};
use crate::fold::{Address, address};

pub const FOUR_VECTORS: Type = Type {
    form: Form::Words,
    size: 64,
};

pub const EIGHT_VECTORS: Type = Type {
    form: Form::Words,
    size: 128,
};

#[inline(always)]
#[total]
pub fn words(size: u32) -> Type
    ensures { result ≡ words_of size }
{
    Type {
        form: Form::Words,
        size,
    }
}

/// The first half of the words, or the second.
pub fn part(value: Datum, index: u32) -> Datum
    requires { index < 2 }
    ensures { result ≡ part_of (value.ty.size / 16) value index }
{
    let count = value.ty.size / 16;
    words(8 * count).at(value.at.saturating_add(count * index))
}

/// The words of both, one after the other.
pub fn joined<level l>(l: &mut Lowerer, count: u32, low: Datum, high: Datum) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × DatumExists l.old low × DatumExists l.old high }
    requires typed {
        (low.ty ≡ words_of (8 * count)) × (high.ty ≡ words_of (8 * count)) × (count ≤ 8)
    }
    ensures meaning { JoinsAt l.old l.new (8 * count) low high result }
    ensures lists { SameLists l.old l.new }
    ensures exists {
        YieldsExisting l.old l.new result × (result.ty ≡ words_of (8 * count + 8 * count))
    }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let first = l.words.len();
    for index in 0..2 * count {
        let word = if index < count {
            l.word(low, index)
        } else {
            l.word(high, index - count)
        };
        l.words.push(word);
    }
    words(16 * count).at(first)
}

pub fn load_four<level l>(l: &mut Lowerer, from: Address) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × AddressExists l.old.b from }
    ensures loads { Loads l.old l.new (words_of 64) from result }
    ensures lists { SameLists l.old l.new }
    ensures exists { YieldsExisting l.old l.new result × (result.ty ≡ words_of 64) }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let low = load_both(l, from);
    let next = address::advance(&mut l.b, from, 32);
    let high = load_both(l, next);
    joined(l, 4, low, high)
}

pub fn load_eight<level l>(l: &mut Lowerer, from: Address) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × AddressExists l.old.b from }
    ensures loads { Loads l.old l.new (words_of 128) from result }
    ensures lists { SameLists l.old l.new }
    ensures exists { YieldsExisting l.old l.new result × (result.ty ≡ words_of 128) }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let low = load_four(l, from);
    let next = address::advance(&mut l.b, from, 64);
    let high = load_four(l, next);
    joined(l, 8, low, high)
}

/// At once where it has a whole vector.
pub fn store_four<level l>(l: &mut Lowerer, to: Address, value: Datum, packs: bool)
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × AddressExists l.old.b to × DatumExists l.old value }
    requires typed { value.ty ≡ words_of 64 }
    ensures stores { StoresAt l.old l.new to value }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let (low, high) = (part(value, 0), part(value, 1));
    store_both(l, to, low, packs);
    let next = address::advance(&mut l.b, to, 32);
    store_both(l, next, high, packs);
}

pub fn store_eight<level l>(l: &mut Lowerer, to: Address, value: Datum)
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × AddressExists l.old.b to × DatumExists l.old value }
    requires typed { value.ty ≡ words_of 128 }
    ensures stores { StoresAt l.old l.new to value }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let (low, high) = (part(value, 0), part(value, 1));
    store_four(l, to, low, false);
    let next = address::advance(&mut l.b, to, 64);
    store_four(l, next, high, false);
}
