// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a lane depends only on the lanes in its place, work on a vector is work on each half.

ghost {
  from Rattle.flat.specs.Internal.Operating.Halving use
    Fits, IsDouble, IsEven, IsShort, IsSplat, IsSplit, IsThirtyTwo, Splits, half_made, half_side,
    split_side
};
ghost { from RattleLemmas.Tests use IsTrue };

use crate::data::halves::FOUR_WORDS;
use crate::data::{halves, several};
use crate::lanes::sides::Side;
use crate::lanes::tasks::{Each, Recipe};
use flat_ir::NONE;

pub fn fits(each: Each, made: Side, a: Side, b: Side, c: Side) -> bool
    ensures { IsTrue result → Fits each made a b c }
{
    matches!(
        each,
        Each::Computes(_) | Each::Tests(_) | Each::Selects | Each::Fuses
    ) && is_thirty_two(made)
        && is_double(a, made)
        && is_double(b, made)
        && is_double(c, made)
}

/// Both halves are then the same.
#[total]
pub fn is_splat(each: Each, made: Side, a: Side) -> bool
    ensures { IsTrue result → IsSplat each made a }
{
    matches!(each, Each::Computes(Recipe::Copies)) && a.count == 0 && a.lane.size == made.lane.size
}

#[total]
pub fn is_thirty_two(side: Side) -> bool
    ensures { IsTrue result → IsThirtyTwo side }
{
    matches!(
        (side.lane.size, side.count),
        (1, 32) | (2, 16) | (4, 8) | (8, 4)
    )
}

pub fn is_double(side: Side, made: Side) -> bool
    ensures { IsTrue result → IsDouble side made }
{
    side.count == 0
        || side.count == made.count
            && side.lane.size == made.lane.size
            && side.value.ty == FOUR_WORDS
}

#[total]
pub fn of_result(made: Side) -> Side
    ensures { result ≡ half_made made }
{
    Side {
        count: made.count / 2,
        ..made
    }
}

/// A scalar is in both.
pub fn half(side: Side, index: u32) -> Side
    requires { index < 2 }
    ensures { result ≡ half_side side index }
{
    let value = if side.count == 0 {
        side.value
    } else {
        halves::half(side.value, index)
    };
    Side {
        value,
        count: side.count / 2,
        ..side
    }
}

/// Whether it has more than `least` bytes on some side, and lanes of any sizes.
pub fn splits(each: Each, least: u32, made: Side, a: Side, b: Side, c: Side) -> bool
    requires { IsShort made × IsShort a × IsShort b × IsShort c }
    ensures { IsTrue result → Splits each made a b c }
{
    matches!(
        each,
        Each::Computes(_) | Each::Tests(_) | Each::Selects | Each::Fuses
    ) && bytes(made).max(bytes(a)).max(bytes(b)).max(bytes(c)) > least
        && is_even(made)
        && is_split(a, made)
        && is_split(b, made)
        && is_split(c, made)
}

#[inline(always)]
pub fn bytes(side: Side) -> u32
    requires { IsShort side }
    ensures { result ≡ side.count * side.lane.size }
{
    side.count * side.lane.size
}

fn is_even(side: Side) -> bool
    requires { IsShort side }
    ensures { IsTrue result → IsEven side }
{
    let size = bytes(side);
    0 < side.count && side.count % 2 == 0 && 0 < side.lane.size && 0 < size && size % 16 == 0
}

fn is_split(side: Side, made: Side) -> bool
    requires { IsShort side }
    ensures { IsTrue result → IsSplit side made }
{
    side.count == 0
        || side.count == made.count
            && is_even(side)
            && side.value.ty == several::words(bytes(side))
            && side.value.at < NONE - 2
}

/// Whether it has so many bytes, and halves.
pub fn is_halved(side: Side, size: u32) -> bool
    requires { IsShort side }
    ensures { IsTrue result → IsSplit side side × IsEven side }
{
    bytes(side) == size && is_even(side) && is_split(side, side)
}

pub fn part(side: Side, index: u32) -> Side
    requires { index < 2 }
    ensures { result ≡ split_side side index }
{
    let value = if side.count == 0 {
        side.value
    } else {
        several::part(side.value, index)
    };
    Side {
        value,
        count: side.count / 2,
        ..side
    }
}
