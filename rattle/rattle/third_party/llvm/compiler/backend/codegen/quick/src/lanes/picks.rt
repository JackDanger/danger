//===-- X86ISelLowering.cpp - X86 DAG Lowering Implementation -------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Moving the lanes of sixteen bytes all at once.

ghost { from Rattle.flat.specs.Internal.Data use SameLists };
ghost { from Rattle.flat.specs.Internal.Existing use ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use IsBacked, StaysListedWith, YieldsExisting };
ghost { from Rattle.flat.specs.Internal.Operating.Long use OnNone };
ghost {
  from Rattle.flat.specs.Internal.Operating.Picks use
    AreHalves, IsMask, IsWhole, Looks, Picks, TakeTurns, Weaves, byte_from, joined, mask_of
};
ghost { from Rattle.flat.specs.Internal.Operating.Sides use SideExists };
ghost { from Rattle.flat.specs.Internal.Operating.Slow use DoesVector };
ghost { from Rattle.flat.specs.Internal.Types use IsType };
ghost { from Rattle.flat.types use lanes-tasks-Task as Task };
ghost { from Rattle.flat_ir.specs.Operators use is_width };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::data::vectors::{TWO_WORDS, packed, unpacked};
use crate::data::{Datum, Lowerer, Type};
use crate::fold;
use crate::lanes::sides::Side;
use crate::lanes::{filled, moving, on_lanes, weaving};
use flat_ir::*;
use mir::{Element, List};

/// Added to an index, it sets the top bit of those past the table.
const PAST: u64 = 0x7070_7070_7070_7070;

/// The byte of a mask that picks a zero.
const NOTHING: u32 = 0x80;

const HALF_NOTHING: u128 = 0x8080_8080_8080_8080;

/// Eight bytes times this are both halves.
const TWICE: u128 = (1 << 64) + 1;

const ALL_NOTHING: u128 = 0x8080_8080_8080_8080_8080_8080_8080_8080;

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
    if !is_whole(l, table)
        || !is_whole(l, indices)
        || table.count != 16
        || indices.count != 16
        || made.count != 16
        || made.lane.size != 1
        || !matches!(block, None | Some(16))
    {
        return moving::swizzle(l, block, ty, made, table, indices);
    }
    let entries = packed(l, table.value);
    let wanted = packed(l, indices.value);
    let found = look_up(l, entries, wanted);
    unpacked(l, found)
}

fn is_whole(l: &Lowerer, side: Side) -> bool
    requires { SideExists l.now side }
    ensures { IsTrue result → IsWhole side }
{
    side.value.ty == TWO_WORDS && side.count * side.lane.size == VECTOR_BYTES as u32
}

fn look_up<level l>(l: &mut Lowerer, entries: Value, wanted: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b entries × ValueExists l.old.b wanted }
    ensures meaning { Looks l.old l.new result entries wanted }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let past = filled(l, PAST);
    let kept = on_lanes(l, LANE_ADD_CLAMPED, 1, wanted, past);
    on_lanes(l, LANE_PICK, 1, entries, kept)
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
    let (count, size) = (a.count, a.lane.size);
    if !is_whole(l, a)
        || !is_whole(l, b)
        || b.count != count
        || made.count != count
        || made.lane.size != size
        || indices.len() != count as usize
        || !are_below(indices.copy(), 2 * count)
    {
        return weaving::shuffle(l, indices, ty, made, a, b);
    }
    let first = mask(indices.copy(), 0, count, size);
    let second = mask(indices, count, count, size);
    let left = packed(l, a.value);
    let right = packed(l, b.value);
    let woven = weave(l, size, left, first, right, second);
    unpacked(l, woven)
}

fn are_below(indices: List<'_, u32>, limit: u32) -> bool
    ensures { IsTrue result → All (◌< limit) indices }
{
    for index in indices {
        if index >= limit {
            return false;
        }
    }
    true
}

/// For each byte of the result, its place among so many lanes from the first on.
pub(super) fn mask(mut indices: List<'_, u32>, first: u32, count: u32, size: u32) -> u128
    requires {
        IsTrue (is_width size) × (count * size ≡ 16) × (count ≤ length indices) × (first ≤ 48)
    }
    ensures { IsMask indices first count size 16 result }
{
    let (mut mask, mut from) = (0u128, 0);
    for place in 0..16u32 {
        if place % size == 0 {
            from = indices.next().unwrap();
        }
        let byte = byte_from(from, first, count, size, place % size);
        mask += (byte as u128) << (8 * place);
    }
    mask
}

fn byte_from(from: u32, first: u32, count: u32, size: u32, part: u32) -> u32
    requires { IsTrue (is_width size) × (count * size ≡ 16) × (part < size) × (first ≤ 48) }
    ensures { (result ≡ byte_from from first count size part) × (result < 256) }
{
    if first <= from && from < first + count {
        (from - first) * size + part
    } else {
        NOTHING
    }
}

/// Each side through its mask.
pub(super) fn weave<level l>(
    l: &mut Lowerer,
    size: u32,
    left: Value,
    first: u128,
    right: Value,
    second: u128,
) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b left × ValueExists l.old.b right }
    ensures meaning { Weaves l.old l.new result left first right second }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if let Some(half) = half_in_turns(size, first, second) {
        return on_lanes(l, LANE_UNPACK_LOW + half, byte(size), left, right);
    }
    if size == 4 && first >> 64 == HALF_NOTHING && second % (1 << 64) == HALF_NOTHING {
        return join_halves(l, left, first, right, second);
    }
    if second == ALL_NOTHING {
        pick(l, size, left, first)
    } else if first == ALL_NOTHING {
        pick(l, size, right, second)
    } else {
        let some = pick(l, size, left, first);
        let others = pick(l, size, right, second);
        on_lanes(l, LANE_OR, 8, some, others)
    }
}

/// Whole lanes move with no mask, so each side brings its two to the front.
fn join_halves<level l>(
    l: &mut Lowerer,
    left: Value,
    first: u128,
    right: Value,
    second: u128,
) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b left × ValueExists l.old.b right }
    requires halves { AreHalves first second }
    ensures meaning { Weaves l.old l.new result left first right second }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let low = pick(l, 4, left, first % (1 << 64) * TWICE);
    let high = pick(l, 4, right, (second >> 64) * TWICE);
    on_lanes(l, LANE_UNPACK_LOW, 8, low, high)
}

/// The half of both whose lanes the masks take in turns.
fn half_in_turns(size: u32, first: u128, second: u128) -> Option<u8>
    ensures { IfSome result λ half. TakeTurns size half first second }
{
    let (half, other) = match (size, first) {
        (1, 0x8007_8006_8005_8004_8003_8002_8001_8000) => {
            (0, 0x0780_0680_0580_0480_0380_0280_0180_0080)
        }
        (1, 0x800f_800e_800d_800c_800b_800a_8009_8008) => {
            (1, 0x0f80_0e80_0d80_0c80_0b80_0a80_0980_0880)
        }
        (2, 0x8080_0706_8080_0504_8080_0302_8080_0100) => {
            (0, 0x0706_8080_0504_8080_0302_8080_0100_8080)
        }
        (2, 0x8080_0f0e_8080_0d0c_8080_0b0a_8080_0908) => {
            (1, 0x0f0e_8080_0d0c_8080_0b0a_8080_0908_8080)
        }
        (4, 0x8080_8080_0706_0504_8080_8080_0302_0100) => {
            (0, 0x0706_0504_8080_8080_0302_0100_8080_8080)
        }
        (4, 0x8080_8080_0f0e_0d0c_8080_8080_0b0a_0908) => {
            (1, 0x0f0e_0d0c_8080_8080_0b0a_0908_8080_8080)
        }
        (8, 0x8080_8080_8080_8080_0706_0504_0302_0100) => {
            (0, 0x0706_0504_0302_0100_8080_8080_8080_8080)
        }
        (8, 0x8080_8080_8080_8080_0f0e_0d0c_0b0a_0908) => {
            (1, 0x0f0e_0d0c_0b0a_0908_8080_8080_8080_8080)
        }
        _ => return None,
    };
    if second == other { Some(half) } else { None }
}

pub(crate) fn pick<level l>(l: &mut Lowerer, size: u32, value: Value, mask: u128) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b value }
    ensures meaning { Picks l.old l.new result value mask }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if size == 4
        && let Some(order) = order_of(mask)
    {
        return fold::vectors::lanes_by(&mut l.b, SHUFFLE, 4, value, order);
    }
    let mask = constant(l, (mask % (1 << 64)) as u64, (mask >> 64) as u64);
    on_lanes(l, LANE_PICK, 1, value, mask)
}

/// The order of four lanes, two bits each, if the mask moves such lanes whole.
fn order_of(mask: u128) -> Option<u8>
    ensures { IfSome result λ order. mask ≡ mask_of order }
{
    let order = (mask >> 2 & 3 | mask >> 32 & 12 | mask >> 62 & 48 | mask >> 92 & 192) as u8;
    if mask == mask_of(order) {
        Some(order)
    } else {
        None
    }
}

#[total]
fn mask_of(order: u8) -> u128
    ensures { result ≡ mask_of order }
{
    let order = order as u128;
    let lanes = order % 4 + (order / 4 % 4 << 32) + (order / 16 % 4 << 64) + (order / 64 << 96);
    lanes * 0x0404_0404 + 0x0302_0100_0302_0100_0302_0100_0302_0100
}

pub(crate) fn constant<level l>(l: &mut Lowerer, low: u64, high: u64) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old }
    ensures meaning { OnNone l.old l.new result (joined low high) }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let low = filled(l, low);
    let high = filled(l, high);
    on_lanes(l, LANE_UNPACK_LOW, 8, low, high)
}
