// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How two values may compare.

ghost { from Rattle.flat.specs.Passes.Tracing use answer, is_below, is_equal, is_floats, swapped };
ghost { from RattleLemmas.Options use IfSome };
ghost { from std.Option use some };

use flat_ir::*;

/// How the left value stands to the right one.
#[derive(Clone, Copy)]
pub enum Order {
    Less,
    Equal,
    Greater,
    /// One of the floats is a NaN.
    Unordered,
}

#[derive(Clone, Copy)]
pub enum Family {
    Unsigned,
    Signed,
    Floats,
}

/// The operands of the branch that a span starts with.
#[derive(Clone, Copy)]
pub struct Pair {
    pub left: Value,
    pub right: Value,
    pub width: u8,
    pub family: Family,
}

/// What an operation has done in one run through a span.
#[derive(Clone, Copy)]
pub enum Cell {
    /// It was skipped, or it gives nothing.
    Empty,
    /// It gave this word, or set its variable to it.
    Word(u64),
    /// It made a float of a constant.
    Float,
}

/// What an operation does next.
#[derive(Clone, Copy)]
pub enum Effect {
    Gives(Cell),
    Jumps(Label),
    /// It needs more than the order.
    Unknown,
}

/// How a run through a span ends.
#[derive(Clone, Copy)]
pub enum End {
    Falls,
    Leaves(Label),
    /// At this many operations from the start.
    Stops(u32),
}

/// The order of the same values the other way around.
#[inline(always)]
#[total]
pub fn swapped(order: Order) -> Order
    ensures { result ≡ swapped order }
{
    match order {
        Order::Less => Order::Greater,
        Order::Greater => Order::Less,
        other => other,
    }
}

/// Whether the condition holds of values in this order, if the order says.
#[total]
pub fn answer(family: Family, order: Order, condition: u8) -> Option<bool>
    ensures { IfSome result λ it. answer family order condition ≡ some it }
{
    let (is_below, is_equal) = match order {
        Order::Less => (true, false),
        Order::Equal => (false, true),
        Order::Greater => (false, false),
        Order::Unordered => (true, true),
    };
    let plain = match (family, condition / 2) {
        (_, 2) => is_equal,
        (Family::Unsigned | Family::Floats, 1) | (Family::Signed, 6) => is_below,
        (Family::Unsigned | Family::Floats, 3) | (Family::Signed, 7) => is_below | is_equal,
        (Family::Floats, 5) => is_below & is_equal,
        _ => return None,
    };
    Some(plain != (condition % 2 == 1))
}

#[inline(always)]
#[total]
pub fn order_of(left: u64, right: u64) -> Order
    ensures { (is_below result ≡ ltb left right) × (is_equal result ≡ eqb left right) }
{
    if left < right {
        Order::Less
    } else if left == right {
        Order::Equal
    } else {
        Order::Greater
    }
}

#[inline(always)]
#[total]
pub fn is_floats(family: Family) -> bool
    ensures { result ≡ is_floats family }
{
    matches!(family, Family::Floats)
}
