// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sixteen bytes that stay in a vector register, and the way to and from words.

ghost { from Rattle.flat.specs.Internal.Data use Loads, SameLists, StoresAt, StoresInPlace };
ghost { from Rattle.flat.specs.Internal.Existing use AddressExists, ValueExists, VariableExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost {
  from Rattle.flat.specs.Internal.Holding use
    DatumExists, IsBacked, StaysListed, StaysListedWith, YieldsExisting
};
ghost {
  from Rattle.flat.specs.Internal.Operating.Vectors use
    GetsVector, IsHalf, IsWholeOf, Packs, SetsVector, Unpacks, two_words
};
ghost { from Rattle.layout.specs.Internal.Functions use IsCurrent };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::data::{Datum, Form, Lowerer, Type, memory};
use crate::fold::{Address, vectors};
use flat_ir::*;
use layout::{Layouts, ShapeId};

/// The type of the values that a vector can hold.
pub const TWO_WORDS: Type = Type {
    form: Form::Words,
    size: VECTOR_BYTES as u32,
};

/// A variable for a vector is declared as one for a float.
pub const HOME: Type = Type {
    form: Form::Float,
    size: 8,
};

use limits::MAX_VECTOR_WRAPPERS;

/// Whether a value is likely to be used whole: a vector, an array of small elements, or a struct
/// around one.
pub fn suits(layouts: &Layouts<'_>, mut shape: ShapeId, bytes: u32) -> bool
    requires { IsCurrent layouts.now shape }
{
    for _ in 0..MAX_VECTOR_WRAPPERS {
        if layouts.layout(shape).size() != bytes as u64 {
            return false;
        }
        match layouts.kind(shape) {
            layout::Kind::Simd(_) => return true,
            layout::Kind::Array(count) => return count >= 4,
            layout::Kind::Instance => {
                let Some(found) = layouts.find_shape(shape) else {
                    return false;
                };
                let Some(field) = layouts.field(shape, 0, 0) else {
                    return false;
                };
                if found.variant_count() != 1 {
                    return false;
                }
                shape = field;
            }
            _ => return false,
        }
    }
    false
}

/// The vector's halves. They are dropped again if nothing reads them.
pub fn unpacked<level l>(l: &mut Lowerer, vector: Value) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b vector }
    ensures meaning { Unpacks l.old l.new vector result }
    ensures objects { l.new.b.objects ≡ l.old.b.objects }
    ensures lists { SameLists l.old l.new }
    ensures exists { YieldsExisting l.old l.new result × (result.ty ≡ two_words) }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let low = vectors::get_lane(&mut l.b, 8, 0, vector);
    let first = l.words.push(low);
    let high = vectors::get_lane(&mut l.b, 8, 1, vector);
    l.words.push(high);
    TWO_WORDS.at(first)
}

/// The vector whose halves these words are.
pub fn whole(l: &Lowerer, value: Datum) -> Option<Value>
    requires { IsBacked l.now × DatumExists l.now value }
    ensures meaning { IfSome result (IsWholeOf l.now value) }
    ensures exists { IfSome result (ValueExists l.now.b) }
{
    if value.ty != TWO_WORDS {
        return None;
    }
    let (low, high) = (l.b.at(l.word(value, 0)), l.b.at(l.word(value, 1)));
    if is_half(low, 0) && is_half(high, 1) && low.a == high.a {
        Some(low.a)
    } else {
        None
    }
}

#[inline(always)]
#[total]
fn is_half(it: Op, index: u8) -> bool
    ensures { IsTrue result → IsHalf it index }
{
    it.kind == Kind::GetLane && it.width == 8 && it.x == index
}

/// The same bytes in a vector.
pub fn packed<level l>(l: &mut Lowerer, value: Datum) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × DatumExists l.old value }
    ensures meaning { Packs l.old l.new value result }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if let Some(vector) = whole(l, value) {
        return vector;
    } else if value.ty != TWO_WORDS {
        return l.decline();
    }
    let (low, high) = (l.word(value, 0), l.word(value, 1));
    let half = vectors::set_lane(&mut l.b, 8, 0, ANY, low);
    vectors::set_lane(&mut l.b, 8, 1, half, high)
}

pub fn load<level l>(l: &mut Lowerer, from: Address) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × AddressExists l.old.b from }
    ensures loads { Loads l.old l.new two_words from result }
    ensures lists { SameLists l.old l.new }
    ensures exists { YieldsExisting l.old l.new result × (result.ty ≡ two_words) }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let vector = vectors::load(&mut l.b, from);
    unpacked(l, vector)
}

/// Of any value, and at once if it is a whole vector.
pub fn store<level l>(l: &mut Lowerer, to: Address, value: Datum)
where
    l >= 1,
    logic l
    requires { IsBacked l.old × AddressExists l.old.b to × DatumExists l.old value }
    ensures stores { StoresAt l.old l.new to value }
    ensures objects { StoresInPlace l.old l.new to value }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    match whole(l, value) {
        Some(vector) => vectors::store(&mut l.b, to, vector),
        None => memory::store(l, to, value),
    }
}

/// In one piece, even if the words have to be put together first.
pub fn store_packed<level l>(l: &mut Lowerer, to: Address, value: Datum)
where
    l >= 1,
    logic l
    requires { IsBacked l.old × AddressExists l.old.b to × DatumExists l.old value }
    ensures stores { StoresAt l.old l.new to value }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let vector = packed(l, value);
    vectors::store(&mut l.b, to, vector);
}

pub fn get<level l>(l: &mut Lowerer, variable: Variable) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × VariableExists l.old.b variable }
    ensures meaning { GetsVector l.old l.new variable result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let vector = l.b.get(variable);
    unpacked(l, vector)
}

pub fn set<level l>(l: &mut Lowerer, variable: Variable, value: Datum)
where
    l >= 1,
    logic l
    requires { IsBacked l.old × VariableExists l.old.b variable × DatumExists l.old value }
    ensures sets { SetsVector l.old l.new variable value }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let vector = packed(l, value);
    l.b.set(variable, vector, false);
}
