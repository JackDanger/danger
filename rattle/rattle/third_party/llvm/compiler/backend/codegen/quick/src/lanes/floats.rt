//===-- X86ISelLowering.cpp - X86 DAG Lowering Implementation -------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Operators on all the floats of a vector at once.

ghost { from Rattle.flat.specs.Internal.Existing use ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use IsBacked, StaysListedWith, YieldsExisting };
ghost {
  from Rattle.flat.specs.Internal.Operating.Floating use
    Fills, IsWay, TakesWhole, halves, made_by, nearly_half, rounded_away, signs, way_for
};
ghost { from Rattle.flat.specs.Internal.Operating.Long use OnOne, OnTwo, on, spread };
ghost { from Rattle.flat.specs.Internal.Operating.Sides use SideExists };
ghost { from Rattle.flat.specs.Internal.Operating.Slow use DoesVector };
ghost { from Rattle.flat.types use data-Form as Form, lanes-tasks-Task as Task };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::data::vectors::{packed, unpacked};
use crate::data::{Datum, Form, Lowerer};
use crate::fold;
use crate::lanes::sides::{Side, lane};
use crate::lanes::tasks::{Each, Recipe};
use crate::lanes::{filled, on_lanes};
use flat_ir::*;
use mir::{BinaryOp, Rounding, UnaryOp};

/// In place of an operation's code: the left side stays as it is.
const KEEPS: u8 = 255;

// These take more than one operation on the left side.
const NEGATES: u8 = 254;

const CLEARS_SIGNS: u8 = 253;

const ROUNDS_AWAY: u8 = 252;

/// An operation on lanes, and whether each of its operands is the first.
#[derive(Clone, Copy)]
pub struct Way {
    code: u8,
    left_is_first: bool,
    right_is_first: bool,
}

pub fn way(each: Each, made: Side, a: Side, b: Side) -> Option<Way>
    ensures { IfSome result (IsWay each made a b) }
{
    if fills(a, made) && fills(b, made) {
        way_for(each)
    } else {
        None
    }
}

#[total]
pub(super) fn fills(side: Side, made: Side) -> bool
    ensures { IsTrue result → Fills side made }
{
    let is_wide = made.lane.size == 4 && made.count == 4 || made.lane.size == 8 && made.count == 2;
    let is_counted = side.count == made.count || side.count == 0;
    side.lane.form == Form::Float && is_wide && is_counted && side.lane.size == made.lane.size
}

#[total]
fn way_for(each: Each) -> Option<Way>
    ensures { result ≡ way_for each }
{
    match each {
        Each::Computes(Recipe::Copies) => of(KEEPS, true, true),
        Each::Computes(Recipe::Binary(BinaryOp::Add(_))) => in_order(LANE_FLOAT_ADD),
        Each::Computes(Recipe::Binary(BinaryOp::Sub(_))) => in_order(LANE_FLOAT_SUB),
        Each::Computes(Recipe::Binary(BinaryOp::Mul(_))) => in_order(LANE_FLOAT_MULTIPLY),
        Each::Computes(Recipe::Binary(BinaryOp::Div(_))) => in_order(LANE_FLOAT_DIVIDE),
        Each::Computes(Recipe::Unary(UnaryOp::Sqrt(_))) => of(LANE_FLOAT_ROOT, true, true),
        Each::Computes(Recipe::Unary(UnaryOp::Neg)) => of(NEGATES, true, true),
        Each::Computes(Recipe::Unary(UnaryOp::Abs(_))) => of(CLEARS_SIGNS, true, true),
        Each::Computes(Recipe::Unary(UnaryOp::ToWhole(_, rounding))) => match rounding {
            Rounding::TowardZero => of(LANE_FLOAT_TO_ZERO, true, true),
            Rounding::TowardNegative => of(LANE_FLOAT_DOWN, true, true),
            Rounding::TowardPositive => of(LANE_FLOAT_UP, true, true),
            Rounding::TiesAway => of(ROUNDS_AWAY, true, true),
            Rounding::TiesEven => None,
        },
        Each::Tests(Recipe::Binary(BinaryOp::Eq)) => in_order(LANE_FLOAT_EQUAL),
        Each::Tests(Recipe::Binary(BinaryOp::Ne)) => in_order(LANE_FLOAT_NOT_EQUAL),
        Each::Tests(Recipe::Binary(BinaryOp::Lt)) => in_order(LANE_FLOAT_LESS),
        Each::Tests(Recipe::Binary(BinaryOp::Le)) => in_order(LANE_FLOAT_LESS_OR_EQUAL),
        Each::Tests(Recipe::Binary(BinaryOp::Gt)) => of(LANE_FLOAT_LESS, false, true),
        Each::Tests(Recipe::Binary(BinaryOp::Ge)) => of(LANE_FLOAT_LESS_OR_EQUAL, false, true),
        _ => None,
    }
}

#[inline(always)]
#[total]
fn in_order(code: u8) -> Option<Way>
    ensures { result ≡ Some (record { code = code; left_is_first = true; right_is_first = false }) }
{
    of(code, true, false)
}

#[inline(always)]
#[total]
fn of(code: u8, left_is_first: bool, right_is_first: bool) -> Option<Way>
    ensures {
        result ≡ Some
          (record { code = code; left_is_first = left_is_first; right_is_first = right_is_first })
    }
{
    Some(Way {
        code,
        left_is_first,
        right_is_first,
    })
}

pub fn at_once<level l>(l: &mut Lowerer, way: Way, made: Side, a: Side, b: Side) -> Datum
where
    l >= 1,
    logic l
    requires exist {
        IsBacked l.old × SideExists l.old made × SideExists l.old a × SideExists l.old b
    }
    requires floats { (a.lane.form ≡ Form.Float) × (b.lane.form ≡ Form.Float) }
    ensures meaning {
        (each : _) (ty : _) (c : _)
        → IsWay each made a b way
        → DoesVector l.old l.new (Task.Builds each) ty made a b c result
    }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let first = whole(l, a);
    let second = whole(l, b);
    let left = either(way.left_is_first, first, second);
    let right = either(way.right_is_first, first, second);
    let vector = operate(l, way.code, made.lane.width(), left, right);
    unpacked(l, vector)
}

#[inline(always)]
#[total]
fn either(is_first: bool, first: Value, second: Value) -> Value
    ensures { result ≡ cond is_first first second }
{
    if is_first { first } else { second }
}

fn operate<level l>(l: &mut Lowerer, code: u8, width: u8, left: Value, right: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b left × ValueExists l.old.b right }
    ensures meaning { OnTwo l.old l.new result left right (made_by code width) }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    match code {
        KEEPS => left,
        // The carry out of a lane's top bit is lost.
        NEGATES => with_word(l, LANE_ADD, width, left, signs(width)),
        CLEARS_SIGNS => with_word(l, LANE_AND, width, left, u64::MAX - signs(width)),
        ROUNDS_AWAY => round_away(l, width, left),
        _ => on_lanes(l, code, width, left, right),
    }
}

/// The second operand has the word in both halves.
pub(super) fn with_word<level l>(
    l: &mut Lowerer,
    code: u8,
    width: u8,
    value: Value,
    word: u64,
) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b value }
    ensures meaning { OnOne l.old l.new result value λ x. on code width x (spread 8 word) }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let other = filled(l, word);
    on_lanes(l, code, width, value, other)
}

/// x86 lacks this one, so move almost a half away from zero and then truncate.
fn round_away<level l>(l: &mut Lowerer, width: u8, value: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b value }
    ensures meaning { OnOne l.old l.new result value (rounded_away width) }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let step = nearly_half(l, width, value);
    let moved = on_lanes(l, LANE_FLOAT_ADD, width, value, step);
    on_lanes(l, LANE_FLOAT_TO_ZERO, width, moved, moved)
}

/// With the sign of each lane.
fn nearly_half<level l>(l: &mut Lowerer, width: u8, value: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b value }
    ensures meaning { OnOne l.old l.new result value (nearly_half width) }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let sign = with_word(l, LANE_AND, width, value, signs(width));
    with_word(l, LANE_OR, width, sign, halves(width))
}

/// The top bit of each lane in a word.
#[total]
fn signs(width: u8) -> u64
    ensures { result ≡ signs width }
{
    if width == 4 {
        0x8000_0000_8000_0000
    } else {
        0x8000_0000_0000_0000
    }
}

/// The largest number below one half, in each lane of a word.
#[total]
fn halves(width: u8) -> u64
    ensures { result ≡ halves width }
{
    if width == 4 {
        0x3EFF_FFFF_3EFF_FFFF
    } else {
        0x3FDF_FFFF_FFFF_FFFF
    }
}

/// A scalar goes in each lane.
pub(crate) fn whole<level l>(l: &mut Lowerer, side: Side) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × SideExists l.old side }
    ensures meaning { TakesWhole l.old l.new side result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if side.count > 0 {
        return packed(l, side.value);
    }
    let word = lane(l, side, 0, Form::Unsigned);
    fold::vectors::broadcast(&mut l.b, side.lane.width(), word.at)
}
