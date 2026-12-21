// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A test of whether bytes have their top bits set is read off the bytes themselves.

ghost { from Rattle.flat.specs.Internal.Data use SameLists };
ghost { from Rattle.flat.specs.Internal.Existing use IsIndexed, ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use IsBacked, StaysListedWith };
ghost { from Rattle.flat.specs.Internal.Operating.Long use TakesSigns };
ghost { from Rattle.flat.specs.Internal.Operating.Tops use IsOn, IsSpreadOf, TestsTops };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::builder::Builder;
use crate::data::Lowerer;
use crate::fold;
use crate::lanes::packs;
use flat_ir::*;

pub fn signs<level l>(l: &mut Lowerer, width: u8, mask: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b mask }
    ensures meaning { TakesSigns l.old l.new width mask result }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if width == 1
        && let Some((bytes, how)) = tested(&l.b, mask)
    {
        return fold::vectors::tops(&mut l.b, how, bytes);
    }
    packs::signs(l, width, mask)
}

/// The bytes of which the mask says that they are above 127, with zero, or below 128, with one.
fn tested(b: &Builder, mask: Value) -> Option<(Value, u8)>
    requires { IsIndexed b.now × ValueExists b.now mask }
    ensures meaning { IfSome result λ it. TestsTops b.now mask it.0 it.1 }
    ensures exists { IfSome result λ it. ValueExists b.now it.0 }
{
    let flipped = b.at(mask);
    let same = b.at(flipped.a);
    let most = b.at(same.a);
    if !is_on(flipped, LANE_XOR, 8)
        || !is_spread(b, flipped.b, 8, u64::MAX)
        || !is_on(same, LANE_EQUAL, 1)
        || !is_on(most, LANE_MAX, 1)
        || most.b != same.b
    {
        None
    } else if is_spread(b, most.b, 1, 127) {
        Some((most.a, 0))
    } else if is_spread(b, most.a, 1, 128) {
        Some((most.b, 1))
    } else {
        None
    }
}

#[inline(always)]
#[total]
pub(super) fn is_on(it: Op, code: u8, width: u8) -> bool
    ensures { IsTrue result → IsOn it code width }
{
    it.kind == Kind::Lanes && it.x == code && it.width == width
}

pub(super) fn is_spread(b: &Builder, value: Value, width: u8, number: u64) -> bool
    requires { IsIndexed b.now × ValueExists b.now value }
    ensures { IsTrue result → IsSpreadOf b.now value width number }
{
    let it = b.at(value);
    if it.kind == Kind::Broadcast
        && it.width == width
        && let Some(bits) = fold::bits(b, it.a)
    {
        bits == number
    } else {
        false
    }
}
