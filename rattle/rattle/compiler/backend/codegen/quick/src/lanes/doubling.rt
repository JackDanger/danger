// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Work on a vector of eight bytes is half of the work on one that has its lanes twice.

ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use IsBacked, StaysListed };
ghost {
  from Rattle.flat.specs.Internal.Operating.Doubling use Doubles, Fits, IsBrief, IsHalf, twice_made
};
ghost { from Rattle.flat.specs.Internal.Operating.Sides use SideExists };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::data::{Lowerer, several};
use crate::lanes::sides::Side;
use crate::lanes::tasks::{Each, Recipe};
use crate::lanes::{casts, integers, threes};
use flat_ir::Kind;
use mir::BinaryOp::{BitAnd, BitOr, BitXor, Shl, Shr};

pub fn fits(each: Each, made: Side, a: Side, b: Side, c: Side) -> bool
    ensures { IsTrue result → Fits each made a b c }
{
    matches!(
        each,
        Each::Computes(_) | Each::Tests(_) | Each::Selects | Each::Fuses
    ) && is_brief(made)
        && is_half(a, made)
        && is_half(b, made)
        && is_half(c, made)
}

#[total]
fn is_brief(side: Side) -> bool
    ensures { IsTrue result → IsBrief side }
{
    matches!(
        (side.lane.size, side.count),
        (1, 8 | 16) | (2, 4 | 8) | (4, 2 | 4) | (8, 2)
    )
}

fn is_half(side: Side, made: Side) -> bool
    ensures { IsTrue result → IsHalf side made }
{
    side.count == 0
        || side.count == made.count
            && is_brief(side)
            && side.value.ty == several::words(side.count * side.lane.size)
}

/// Whether some side has eight bytes, and the longer work is done at once. For a few lanes, the way to
/// a vector register and back costs more than it saves.
pub fn pays(l: &Lowerer, each: Each, made: Side, a: Side, b: Side, c: Side) -> bool {
    if needs_constants(l, each, a, b) {
        return false;
    }
    let (made, a, b, c) = (longer(made), longer(a), longer(b), longer(c));
    (made.value.ty.size == 16 || a.value.ty.size == 16)
        && made.count / 2 >= fewest(each)
        && (casts::keeps(each, made, a)
            || casts::widens(each, made, a)
            || casts::narrows(each, made, a)
            || casts::takes_magnitudes(each, made, a)
            || integers::operator(each, made, a, b).is_some()
            || integers::test(each, made, a, b).is_some()
            || threes::selects(each, made, a, b, c))
}

/// Lanes of their own know a constant, and are shifted by it.
fn needs_constants(l: &Lowerer, each: Each, a: Side, b: Side) -> bool {
    match each {
        Each::Computes(Recipe::Binary(Shl(_) | Shr(_))) => b.count != 0,
        Each::Computes(Recipe::Copies) => {
            let made_by = l.b.ops.as_slice().get(a.value.at as usize);
            matches!(made_by, Some(it) if it.kind == Kind::Constant)
        }
        _ => false,
    }
}

#[total]
fn fewest(each: Each) -> u32 {
    match each {
        Each::Computes(Recipe::Binary(BitAnd | BitOr | BitXor)) => 8,
        _ => 4,
    }
}

/// Its form once it is doubled.
fn longer(side: Side) -> Side {
    if side.count == 0 {
        return side;
    }
    let count = side.count.saturating_mul(2);
    let ty = several::words(count.saturating_mul(side.lane.size));
    Side {
        value: ty.at(side.value.at),
        count,
        ..side
    }
}

#[total]
pub fn of_result(made: Side) -> Side
    requires { IsBrief made }
    ensures { result ≡ twice_made made }
{
    Side {
        count: made.count + made.count,
        ..made
    }
}

/// A scalar stays as it is.
pub fn twice<level l>(l: &mut Lowerer, side: Side, made: Side) -> Side
where
    l >= 1,
    logic l
    requires { IsBacked l.old × SideExists l.old side × IsHalf side made }
    ensures meaning { Doubles l.old l.new side result }
    ensures exists { StaysListed l.old l.new × SideExists l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if side.count == 0 {
        return side;
    }
    let words = side.count * side.lane.size / 8;
    Side {
        value: several::joined(l, words, side.value, side.value),
        count: side.count + side.count,
        ..side
    }
}
