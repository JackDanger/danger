// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Casts between integers of 128 bits and floats, with no branch.

ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use DatumExists, IsBacked, YieldsExisting };
ghost { from Rattle.flat.specs.Internal.Operating.Halves use HasSigns, IsAnyCast };
ghost { from Rattle.flat.specs.Internal.Operating.Numbers use CastsTo };
ghost { from Rattle.flat.specs.Internal.Operating.Vectors use two_words };
ghost { from Rattle.flat.specs.Internal.Scalars use bytes_of };
ghost { from Rattle.flat.specs.Internal.Types use IsType, is_float };
ghost { from RattleLemmas.Options use IsSome };
ghost { from RattleLemmas.Tests use IsTrue };

mod programs;
mod rounding;
mod truncating;

use super::{Signs, paired};
use crate::data::vectors::TWO_WORDS;
use crate::data::{Datum, Lowerer, Type, WORD};
use crate::fold::bytes::{to_float, to_word};
use machine::Float;

/// In either direction, all the casts that are defined give the same result.
pub fn cast<level l>(l: &mut Lowerer, signs: Signs, value: Datum, to: Type) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × DatumExists l.old value × IsType to }
    ensures meaning { CastsTo l.old l.new to value result (HasSigns signs IsAnyCast) }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if value.ty == TWO_WORDS && to.is_float() && signs.from.is_some() {
        from_integer(l, signs, value, to)
    } else if value.ty.is_float() && to == TWO_WORDS && signs.to.is_some() {
        to_integer(l, signs, value)
    } else {
        WORD.at(l.decline())
    }
}

fn from_integer<level l>(l: &mut Lowerer, signs: Signs, value: Datum, to: Type) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × DatumExists l.old value }
    requires given {
        (value.ty ≡ two_words) × IsType to × IsTrue (is_float to.form) × IsSome signs.from
    }
    ensures meaning { CastsTo l.old l.new to value result (HasSigns signs IsAnyCast) }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let format = format_of(to);
    let words = (l.word(value, 0), l.word(value, 1));
    let bits = rounding::nearest(&mut l.b, signs.from.unwrap(), format, words);
    to.at(to_float(&mut l.b, bits, bytes_of(format)))
}

fn to_integer<level l>(l: &mut Lowerer, signs: Signs, value: Datum) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × DatumExists l.old value }
    requires given { IsTrue (is_float value.ty.form) × IsSome signs.to }
    ensures meaning { CastsTo l.old l.new two_words value result (HasSigns signs IsAnyCast) }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let format = format_of(value.ty);
    let bits = to_word(&mut l.b, value.at, bytes_of(format));
    let (low, high) = truncating::clamped(&mut l.b, signs.to.unwrap(), format, bits);
    paired(l, low, high)
}

#[inline(always)]
#[total]
fn format_of(ty: Type) -> Float
    ensures { IsType ty → IsTrue (is_float ty.form) → ty.size ≡ bytes_of result }
{
    if ty.size == 4 { Float::F32 } else { Float::F64 }
}

#[inline(always)]
#[total]
fn bytes_of(format: Float) -> u8
    ensures { result ≡ bytes_of format }
{
    match format {
        Float::F32 => 4,
        Float::F64 => 8,
    }
}
