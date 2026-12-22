//===-- X86ISelLowering.cpp - X86 DAG Lowering Implementation -------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! A choice by the bits of a word, in all the lanes of sixteen bytes at once.

ghost { from Rattle.flat.specs.Internal.Data use SameLists };
ghost { from Rattle.flat.specs.Internal.Existing use ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use IsBacked, StaysListedWith, YieldsExisting };
ghost {
  from Rattle.flat.specs.Internal.Operating.Flags use
    Fits, Follows, IsBeside, Marks, bits_for, places_for
};
ghost { from Rattle.flat.specs.Internal.Operating.Floating use IsSixteen };
ghost { from Rattle.flat.specs.Internal.Operating.Long use OnNone };
ghost { from Rattle.flat.specs.Internal.Operating.Sides use SideExists };
ghost { from Rattle.flat.specs.Internal.Operating.Slow use DoesVector };
ghost { from Rattle.flat.types use lanes-tasks-Each as Each, lanes-tasks-Task as Task };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::data::vectors::unpacked;
use crate::data::{Datum, Lowerer};
use crate::lanes::floats::whole;
use crate::lanes::picks::{constant, pick};
use crate::lanes::sides::Side;
use crate::lanes::tasks::Each;
use crate::lanes::{blend, filled, on_lanes};
use flat_ir::*;

pub fn fits(each: Each, made: Side, a: Side, b: Side, c: Side) -> bool
    ensures { IsTrue result → (each ≡ Each.Follows) × Fits made a b c }
{
    matches!(each, Each::Follows)
        && is_sixteen(made)
        && a.count == 0
        && a.lane.size == 8
        && is_beside(b, made)
        && is_beside(c, made)
}

#[total]
pub(super) fn is_sixteen(side: Side) -> bool
    ensures { IsTrue result → IsSixteen side }
{
    matches!(
        (side.lane.size, side.count),
        (1, 16) | (2, 8) | (4, 4) | (8, 2)
    )
}

#[total]
pub(super) fn is_beside(side: Side, made: Side) -> bool
    ensures { IsTrue result → IsBeside side made }
{
    (side.count == made.count || side.count == 0) && side.lane.size == made.lane.size
}

pub fn at_once<level l>(l: &mut Lowerer, made: Side, a: Side, b: Side, c: Side) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old a × SideExists l.old b × SideExists l.old c }
    requires made { SideExists l.old made }
    ensures meaning {
        (ty : _)
        → Fits made a b c
        → DoesVector l.old l.new (Task.Builds Each.Follows) ty made a b c result
    }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let flags = whole(l, a);
    let on_true = whole(l, b);
    let on_false = whole(l, c);
    let vector = follow(l, made.lane.width(), flags, on_true, on_false);
    unpacked(l, vector)
}

fn follow<level l>(
    l: &mut Lowerer,
    width: u8,
    flags: Value,
    on_true: Value,
    on_false: Value,
) -> Value
where
    l >= 1,
    logic l
    requires {
        IsBacked l.old
        × ValueExists l.old.b flags
        × ValueExists l.old.b on_true
        × ValueExists l.old.b on_false
    }
    ensures meaning { Follows l.old l.new result width flags on_true on_false }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let picks = mask(l, width, flags);
    blend(l, picks, on_true, on_false)
}

/// All ones in the lanes whose bits are set in the first word.
fn mask<level l>(l: &mut Lowerer, width: u8, flags: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b flags }
    ensures meaning { Marks l.old l.new result width flags }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let bytes = pick(l, 1, flags, places_for(width));
    let own = bits_for(l, width);
    let kept = on_lanes(l, LANE_AND, width, bytes, own);
    on_lanes(l, LANE_EQUAL, width, kept, own)
}

/// Each lane gets the byte that has its bit.
#[total]
fn places_for(width: u8) -> u128
    ensures { result ≡ places_for width }
{
    match width {
        1 => 0x0101_0101_0101_0101_0000_0000_0000_0000,
        2 => 0x8000_8000_8000_8000_8000_8000_8000_8000,
        4 => 0x8080_8000_8080_8000_8080_8000_8080_8000,
        _ => 0x8080_8080_8080_8000_8080_8080_8080_8000,
    }
}

/// Each lane's bit, within its byte.
fn bits_for<level l>(l: &mut Lowerer, width: u8) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old }
    ensures meaning { OnNone l.old l.new result (bits_for width) }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    match width {
        1 => filled(l, 0x8040_2010_0804_0201),
        2 => constant(l, 0x0008_0004_0002_0001, 0x0080_0040_0020_0010),
        4 => constant(l, 0x0000_0002_0000_0001, 0x0000_0008_0000_0004),
        _ => constant(l, 1, 2),
    }
}
