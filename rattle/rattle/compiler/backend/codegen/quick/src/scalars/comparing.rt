// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Comparisons of floats. A NaN sets the flags for equal and below, and the one for parity.

ghost { from Rattle.flat.specs.Adding use Has };
ghost { from Rattle.flat.specs.Internal.Existing use GivesExisting, IsIndexed, ValueExists };
ghost { from Rattle.flat.specs.Internal.Fine use AreFine, IsSide, IsWide, Makes };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Operating.Comparing use Answers, IsLiteral, order };
ghost { from Rattle.flat.specs.Internal.Scalars use Grows };
ghost { from Rattle.flat_ir.specs.Operators use format_of, is_wide };
ghost { from Rattle.mid.specs.Ops use compare_floats };
ghost { from Rattle.mid.types use FloatCond };
ghost { from RattleIeee.Float use binary32, binary64 };
ghost { from RattleLemmas.Options use IfSome };
ghost { from std.Bool use cond };

use crate::builder::Builder;
use crate::fold;
use crate::fold::arithmetic::alu;
use crate::fold::bytes::compare;
use flat_ir::*;

/// Only a NaN differs from itself.
pub fn are_equal(b: &mut Builder, width: u8, left: Value, right: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old left × ValueExists b.old right }
    ensures meaning {
        Has b.old left × Has b.old right
        → Grows b.old b.new result × Answers b.old b.new result FloatCond.Eq width left right
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old true left × IsSide b.old true right × IsWide width
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if let Some(x) = literal(b, left, width)
        && let Some(y) = literal(b, right, width)
    {
        return fold::constant(b, are_alike(true, width, x, y) as u64);
    }
    if left == right {
        return compare(b, NO_PARITY, width, left, left);
    }
    let same = compare(b, EQUAL, width, left, right);
    let ordered = compare(b, NO_PARITY, width, left, right);
    alu(b, AND, 4, same, ordered)
}

pub fn differ(b: &mut Builder, width: u8, left: Value, right: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old left × ValueExists b.old right }
    ensures meaning {
        Has b.old left × Has b.old right
        → Grows b.old b.new result × Answers b.old b.new result FloatCond.Ne width left right
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old true left × IsSide b.old true right × IsWide width
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if let Some(x) = literal(b, left, width)
        && let Some(y) = literal(b, right, width)
    {
        return fold::constant(b, are_alike(false, width, x, y) as u64);
    }
    if left == right {
        return compare(b, PARITY, width, left, left);
    }
    let unequal = compare(b, NOT_EQUAL, width, left, right);
    let unordered = compare(b, PARITY, width, left, right);
    alu(b, OR, 4, unequal, unordered)
}

pub fn is_below(b: &mut Builder, or_equal: bool, width: u8, lower: Value, upper: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old lower × ValueExists b.old upper }
    ensures meaning {
        Has b.old lower × Has b.old upper
        → Grows b.old b.new result × Answers b.old b.new result (order or_equal) width lower upper
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old true lower × IsSide b.old true upper × IsWide width
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if let Some(x) = literal(b, lower, width)
        && let Some(y) = literal(b, upper, width)
    {
        return fold::constant(b, are_in_order(or_equal, width, x, y) as u64);
    }
    if or_equal {
        compare(b, ABOVE_OR_EQUAL, width, upper, lower)
    } else {
        compare(b, ABOVE, width, upper, lower)
    }
}

#[inline(always)]
fn literal(b: &Builder, value: Value, width: u8) -> Option<u64>
    requires { IsIndexed b.now × ValueExists b.now value }
    ensures { IfSome result (IsLiteral b.now value width) }
{
    let op = b.at(value);
    if op.kind == Kind::ToFloat && op.width == width {
        fold::bits(b, op.a)
    } else {
        None
    }
}

fn are_in_order(or_equal: bool, width: u8, x: u64, y: u64) -> bool
    ensures {
        is_wide width ≡ true
        → result ≡ compare_floats
            (order or_equal)
            (format_of width)
            (x % 256 ^ width)
            (y % 256 ^ width)
    }
{
    if width == 4 {
        singles_in_order(or_equal, low(x), low(y))
    } else {
        doubles_in_order(or_equal, x, y)
    }
}

fn singles_in_order(or_equal: bool, a: u32, b: u32) -> bool
    ensures { result ≡ compare_floats (order or_equal) binary32 a b }
{
    let (x, y) = (f32::from_bits(a), f32::from_bits(b));
    if or_equal { x <= y } else { x < y }
}

fn doubles_in_order(or_equal: bool, a: u64, b: u64) -> bool
    ensures { result ≡ compare_floats (order or_equal) binary64 a b }
{
    let (x, y) = (f64::from_bits(a), f64::from_bits(b));
    if or_equal { x <= y } else { x < y }
}

/// Whether they are equal, or else whether they differ.
fn are_alike(equal: bool, width: u8, x: u64, y: u64) -> bool
    ensures {
        is_wide width ≡ true
        → result ≡ compare_floats
            (cond equal FloatCond.Eq FloatCond.Ne)
            (format_of width)
            (x % 256 ^ width)
            (y % 256 ^ width)
    }
{
    if width == 4 {
        singles_alike(equal, low(x), low(y))
    } else {
        doubles_alike(equal, x, y)
    }
}

fn singles_alike(equal: bool, a: u32, b: u32) -> bool
    ensures { result ≡ compare_floats (cond equal FloatCond.Eq FloatCond.Ne) binary32 a b }
{
    let (x, y) = (f32::from_bits(a), f32::from_bits(b));
    if equal { x == y } else { x != y }
}

fn doubles_alike(equal: bool, a: u64, b: u64) -> bool
    ensures { result ≡ compare_floats (cond equal FloatCond.Eq FloatCond.Ne) binary64 a b }
{
    let (x, y) = (f64::from_bits(a), f64::from_bits(b));
    if equal { x == y } else { x != y }
}
