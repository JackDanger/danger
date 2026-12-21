//===-- X86ISelLowering.cpp - X86 DAG Lowering Implementation -------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Shifts of each lane.

ghost { from Rattle.flat.specs.Internal.Data use SameLists };
ghost { from Rattle.flat.specs.Internal.Existing use IsIndexed, ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use IsBacked, StaysListedWith };
ghost { from Rattle.flat.specs.Internal.Operating.Long use OnOne, moved };
ghost { from Rattle.flat.specs.Internal.Operating.Shifts use IsShift, Shifts, ShiftsBy, ShiftsIf };
ghost { from Rattle.flat.specs.Internal.Operating.Tops use IsSpreadOf };
ghost { from Rattle.flat.specs.Internal.Writing.Forms use IsShifted, IsWidth };
ghost { from RattleLemmas.Options use IfSome };

use crate::builder::Builder;
use crate::data::Lowerer;
use crate::fold;
use crate::lanes::{filled, on_lanes, select};
use flat_ir::*;

/// In each byte of a word.
const ONES: u64 = 0x0101_0101_0101_0101;

/// Each lane by the count in its place, as far as the lane is wide.
pub fn shift<level l>(
    l: &mut Lowerer,
    operator: u8,
    width: u8,
    value: Value,
    counts: Value,
) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b value × ValueExists l.old.b counts }
    requires known { IsShift operator × IsWidth width × ¬ ((operator ≡ 7) × (width ≡ 8)) }
    ensures meaning { Shifts l.old l.new result operator width value counts }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if let Some(count) = spread_number(&l.b, counts, width) {
        by_constant(
            l,
            operator,
            width,
            value,
            (count % (8 * width as u64)) as u8,
        )
    } else if width >= 4 {
        by_lanes(l, operator, width, value, counts)
    } else {
        by_bits(l, operator, width, value, counts)
    }
}

/// The number in each lane, if it is known and isn't zero.
fn spread_number(b: &Builder, value: Value, width: u8) -> Option<u64>
    requires { IsIndexed b.now × ValueExists b.now value }
    ensures { IfSome result λ n. IsSpreadOf b.now value width n × (0 < n) × (n < 256) }
{
    let it = b.at(value);
    if it.kind == Kind::Broadcast
        && it.width == width
        && let Some(bits) = fold::bits(b, it.a)
        && 0 < bits
        && bits < 256
    {
        Some(bits)
    } else {
        None
    }
}

fn by_lanes<level l>(l: &mut Lowerer, operator: u8, width: u8, value: Value, counts: Value) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b value × ValueExists l.old.b counts }
    requires known { IsShift operator × ((width ≡ 4) ⊎ (width ≡ 8)) }
    ensures meaning { Shifts l.old l.new result operator width value counts }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let most = filled(l, if width == 4 { 0x1F_0000_001F } else { 0x3F });
    let low = on_lanes(l, LANE_AND, width, counts, most);
    let code = match operator {
        SHL => LANE_EACH_LEFT,
        SHR => LANE_EACH_RIGHT,
        _ => LANE_EACH_RIGHT_SIGNED,
    };
    on_lanes(l, code, width, value, low)
}

/// The processor has no such shift of small lanes.
fn by_bits<level l>(l: &mut Lowerer, operator: u8, width: u8, value: Value, counts: Value) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b value × ValueExists l.old.b counts }
    requires known { IsShift operator × ((width ≡ 1) ⊎ (width ≡ 2)) }
    ensures meaning { Shifts l.old l.new result operator width value counts }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let by_one = if_set(l, operator, width, value, counts, 0);
    let by_two = if_set(l, operator, width, by_one, counts, 1);
    let by_four = if_set(l, operator, width, by_two, counts, 2);
    if width == 1 {
        by_four
    } else {
        if_set(l, operator, width, by_four, counts, 3)
    }
}

fn if_set<level l>(
    l: &mut Lowerer,
    operator: u8,
    width: u8,
    value: Value,
    counts: Value,
    bit: u8,
) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b value × ValueExists l.old.b counts }
    requires known { IsShift operator × ((width ≡ 1) ⊎ (width ≡ 2)) × (bit < width + 2) }
    ensures meaning { ShiftsIf l.old l.new result operator width value counts bit }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let mask = at_once(l, SHL, 2, counts, 8 * width - 1 - bit);
    let moved = by_constant(l, operator, width, value, 1 << bit);
    select(l, width, mask, moved, value)
}

fn by_constant<level l>(l: &mut Lowerer, operator: u8, width: u8, value: Value, amount: u8) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b value }
    requires known {
        ((width ≡ 1) × IsShift operator ⊎ IsShifted operator width) × (amount < 8 * width)
    }
    ensures meaning { ShiftsBy l.old l.new result operator width value amount }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if width > 1 {
        at_once(l, operator, width, value, amount)
    } else if operator == SHL {
        bytes_left(l, value, amount)
    } else if operator == SHR {
        bytes_right(l, value, amount)
    } else {
        signed_bytes_right(l, value, amount)
    }
}

pub fn at_once<level l>(l: &mut Lowerer, operator: u8, width: u8, value: Value, amount: u8) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b value }
    requires known { IsShifted operator width }
    ensures meaning { OnOne l.old l.new result value (moved operator width amount) }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    fold::vectors::lanes_by(&mut l.b, operator, width, value, amount)
}

/// Pairs of bytes move together, so what would cross is cleared.
fn bytes_left<level l>(l: &mut Lowerer, value: Value, amount: u8) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b value }
    requires known { amount < 8 }
    ensures meaning { ShiftsBy l.old l.new result 4 1 value amount }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let kept = filled(l, (0xFF >> amount) * ONES);
    let low = on_lanes(l, LANE_AND, 1, value, kept);
    at_once(l, SHL, 2, low, amount)
}

fn bytes_right<level l>(l: &mut Lowerer, value: Value, amount: u8) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b value }
    requires known { amount < 8 }
    ensures meaning { ShiftsBy l.old l.new result 5 1 value amount }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let moved = at_once(l, SHR, 2, value, amount);
    let kept = filled(l, (0xFF >> amount) * ONES);
    on_lanes(l, LANE_AND, 1, moved, kept)
}

/// The sign is where the top bit went.
fn signed_bytes_right<level l>(l: &mut Lowerer, value: Value, amount: u8) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b value }
    requires known { amount < 8 }
    ensures meaning { ShiftsBy l.old l.new result 7 1 value amount }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let moved = bytes_right(l, value, amount);
    let sign = filled(l, (0x80 >> amount) * ONES);
    let flipped = on_lanes(l, LANE_XOR, 1, moved, sign);
    on_lanes(l, LANE_SUB, 1, flipped, sign)
}
