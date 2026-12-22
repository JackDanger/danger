// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Choices between words, and casts that stop at the ends of the range.

ghost { from Rattle.flat.specs.Adding use Has };
ghost { from Rattle.flat.specs.Internal.Existing use GivesExisting, IsIndexed, ValueExists };
ghost { from Rattle.flat.specs.Internal.Fine use AreFine, AreWords, IsSide, IsWide, Makes };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost {
  from Rattle.flat.specs.Internal.Operating.Clamping use
    ClampsFloat, ClampsInteger, ClampsToSigned, ClampsToSmall, KeepsIfPositive, Picks, PicksNumber,
    highest, largest, lowest, range_end
};
ghost { from Rattle.flat.specs.Internal.Scalars use Grows, type_for };
ghost { from Rattle.flat.specs.Internal.Types use HasWidth };
ghost { from Rattle.x64_refinement.specs.Internal.Frame use an_int };
ghost { from RattleLanguage.Syntax use u64 };

use crate::builder::Builder;
use crate::data::{Form, Type, WORD};
use crate::fold;
use crate::fold::arithmetic::{alu, multiply};
use crate::fold::bytes::{compare, to_float};
use crate::fold::selects::choose;
use crate::scalars::{floats, is_large};
use flat_ir::*;

const SIGNED_WORD: Type = Type {
    form: Form::Signed,
    size: 8,
};

/// The first if the test is one, and the second if it is zero.
pub fn pick(b: &mut Builder, test: Value, on_true: Value, on_false: Value) -> Value
    requires {
        IsIndexed b.old
        × ValueExists b.old test
        × ValueExists b.old on_true
        × ValueExists b.old on_false
    }
    ensures meaning {
        Has b.old test × Has b.old on_true × Has b.old on_false
        → Grows b.old b.new result × Picks b.old b.new result test on_true on_false
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old false test × AreWords b.old on_true on_false
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    match fold::bits(b, test) {
        Some(0) => on_false,
        Some(1) => on_true,
        _ => choose(b, test, on_true, on_false),
    }
}

fn pick_number(b: &mut Builder, test: Value, number: u64, other: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old test × ValueExists b.old other }
    ensures meaning {
        Has b.old test × Has b.old other
        → Grows b.old b.new result × PicksNumber b.old b.new result test number other
    }
    ensures fine { AreFine b.old → AreWords b.old test other → Makes b.old b.new false result }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let number = fold::constant(b, number);
    pick(b, test, number, other)
}

pub fn of_integer(b: &mut Builder, from: Type, to: Type, value: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old value × HasWidth to }
    ensures meaning {
        Has b.old value → Grows b.old b.new result × ClampsInteger b.old b.new result from to value
    }
    ensures fine { AreFine b.old → IsSide b.old false value → Makes b.old b.new false result }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let most = fold::constant(b, highest(from, to));
    if !from.is_signed() {
        let is_above = compare(b, ABOVE, 8, value, most);
        return pick(b, is_above, most, value);
    }
    let is_above = compare(b, GREATER, 8, value, most);
    let capped = pick(b, is_above, most, value);
    let least = fold::constant(b, lowest(to));
    let is_below = compare(b, LESS, 8, value, least);
    pick(b, is_below, least, capped)
}

/// The low bytes are the integer's.
pub fn of_float(b: &mut Builder, width: u8, to: Type, value: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old value × HasWidth to }
    ensures meaning {
        Has b.old value → Grows b.old b.new result × ClampsFloat b.old b.new result width to value
    }
    ensures fine {
        AreFine b.old → IsSide b.old true value × IsWide width → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if is_large(to) {
        return to_large(b, width, value);
    } else if !to.is_signed() {
        return to_small(b, width, to, value);
    }
    let word = to_signed(b, width, value);
    if to.width() == 8 {
        word
    } else {
        of_integer(b, SIGNED_WORD, to, word)
    }
}

/// Out of range, the conversion gives just the top bit. One less is the largest number.
fn to_signed(b: &mut Builder, width: u8, value: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old value }
    ensures meaning {
        Has b.old value → Grows b.old b.new result × ClampsToSigned b.old b.new result width value
    }
    ensures fine {
        AreFine b.old → IsSide b.old true value × IsWide width → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let whole = floats::float_to_signed(b, width, value);
    let end = fold::constant(b, range_end(width, SIGNED_WORD));
    let end = to_float(b, end, width);
    let is_high = compare(b, ABOVE_OR_EQUAL, width, value, end);
    let capped = alu(b, SUB, 8, whole, is_high);

    let is_number = compare(b, ABOVE_OR_EQUAL, width, value, value);
    multiply(b, 8, capped, is_number)
}

/// For an unsigned type of less than a word, whose numbers are all below the top bit.
fn to_small(b: &mut Builder, width: u8, to: Type, value: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old value × HasWidth to }
    ensures meaning {
        Has b.old value → Grows b.old b.new result × ClampsToSmall b.old b.new result width to value
    }
    ensures fine {
        AreFine b.old → IsSide b.old true value × IsWide width → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let whole = floats::float_to_signed(b, width, value);
    let capped = of_integer(b, WORD, to, whole);
    if_positive(b, width, value, capped)
}

fn to_large(b: &mut Builder, width: u8, value: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old value }
    ensures meaning {
        Has b.old value
        → Grows b.old b.new result
          × ClampsFloat b.old b.new result width (type_for (an_int u64)) value
    }
    ensures fine {
        AreFine b.old → IsSide b.old true value × IsWide width → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let whole = floats::float_to_large(b, width, value);
    let end = fold::constant(b, range_end(width, WORD));
    let end = to_float(b, end, width);
    let is_high = compare(b, ABOVE_OR_EQUAL, width, value, end);
    let capped = pick_number(b, is_high, u64::MAX, whole);
    if_positive(b, width, value, capped)
}

/// The word if the float is above zero, and otherwise zero.
fn if_positive(b: &mut Builder, width: u8, value: Value, word: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old value × ValueExists b.old word }
    ensures meaning {
        Has b.old value × Has b.old word
        → Grows b.old b.new result × KeepsIfPositive b.old b.new result width value word
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old true value × IsWide width × IsSide b.old false word
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let zero = fold::constant(b, 0);
    let zero = to_float(b, zero, width);
    let is_positive = compare(b, ABOVE, width, value, zero);
    multiply(b, 8, word, is_positive)
}

#[total]
fn largest(ty: Type) -> u64
    requires { HasWidth ty }
    ensures { result ≡ largest ty }
{
    let all = mask(ty.width());
    if ty.is_signed() { all / 2 } else { all }
}

#[total]
fn lowest(ty: Type) -> u64
    requires { HasWidth ty }
    ensures { result ≡ lowest ty }
{
    if ty.is_signed() {
        u64::MAX - largest(ty)
    } else {
        0
    }
}

/// A signed comparison can't see further than the largest signed word.
#[total]
fn highest(from: Type, to: Type) -> u64
    requires { HasWidth to }
    ensures { result ≡ highest from to }
{
    if from.is_signed() && is_large(to) {
        u64::MAX / 2
    } else {
        largest(to)
    }
}

/// The bits of the power of two that is just too large.
#[total]
fn range_end(width: u8, to: Type) -> u64
    requires { HasWidth to }
    ensures { result ≡ range_end width to }
{
    let exponent = to.width() as u64 * 8 + if to.is_signed() { 0 } else { 1 };
    if width == 4 {
        (exponent + 126) * 0x80_0000
    } else {
        (exponent + 1022) * 0x10_0000_0000_0000
    }
}
