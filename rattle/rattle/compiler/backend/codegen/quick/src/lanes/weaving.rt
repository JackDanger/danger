// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A shuffle of 32 bytes, where each half of the result comes from two halves of the operands.

ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use IsBacked, YieldsExisting };
ghost { from Rattle.flat.specs.Internal.Operating.Sides use SideExists };
ghost { from Rattle.flat.specs.Internal.Operating.Slow use DoesVector };
ghost { from Rattle.flat.specs.Internal.Operating.Vectors use two_words };
ghost {
  from Rattle.flat.specs.Internal.Operating.Weaving use
    AreFrom, AreSources, Fits, WeavesHalf, source_of
};
ghost { from Rattle.flat.specs.Internal.Types use IsType };
ghost { from Rattle.flat.types use lanes-tasks-Task as Task };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use drop };

use crate::data::halves::joined;
use crate::data::vectors::{packed, unpacked};
use crate::data::{Datum, Lowerer, Type};
use crate::lanes::halving::{half, is_double, is_thirty_two, of_result};
use crate::lanes::moving;
use crate::lanes::picks::{mask, weave};
use crate::lanes::sides::Side;
use mir::{Element, List};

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
    if fits(made, a, b) && indices.len() == made.count as usize {
        let count = made.count / 2;
        let later = after(indices.copy(), count);
        if let Some(early) = sources(indices.copy(), count)
            && let Some(late) = sources(later.copy(), count)
        {
            let low = from_two(l, indices, made, a, b, early);
            let high = from_two(l, later, made, a, b, late);
            return joined(l, low, high);
        }
    }
    moving::shuffle(l, indices, ty, made, a, b)
}

fn fits(made: Side, a: Side, b: Side) -> bool
    ensures { IsTrue result → Fits made a b }
{
    is_thirty_two(made) && a.count > 0 && b.count > 0 && is_double(a, made) && is_double(b, made)
}

fn after(mut indices: List<'_, u32>, count: u32) -> List<'_, u32>
    requires { count ≤ length indices }
    ensures { result ≡ drop count indices }
{
    for _done in 0..count {
        indices.next().unwrap();
    }
    indices
}

/// The two halves, of four, that so many indices name.
fn sources(indices: List<'_, u32>, count: u32) -> Option<(u32, u32)>
    requires { (0 < count) × (count ≤ 16) × (count ≤ length indices) }
    ensures { IfSome result (AreSources indices count) }
{
    let (least, most) = range(indices.copy(), count);
    let (first, last) = (least / count, most / count);
    if first > 3 || last > 3 {
        return None;
    }
    let second = if last == first { (first + 1) % 4 } else { last };
    if are_from(indices, count, first * count, second * count) {
        Some((first, second))
    } else {
        None
    }
}

fn range(mut indices: List<'_, u32>, count: u32) -> (u32, u32) {
    let (mut least, mut most) = (u32::MAX, 0);
    for _ in 0..count {
        if let Some(from) = indices.next() {
            least = least.min(from);
            most = most.max(from);
        }
    }
    (least, most)
}

fn are_from(mut indices: List<'_, u32>, count: u32, first: u32, second: u32) -> bool
    requires { (count ≤ 16) × (count ≤ length indices) × (first ≤ 48) × (second ≤ 48) }
    ensures { IsTrue result → AreFrom indices count first second count }
{
    for _done in 0..count {
        let from = indices.next().unwrap();
        if !(first <= from && from < first + count || second <= from && from < second + count) {
            return false;
        }
    }
    true
}

fn source(a: Side, b: Side, which: u32) -> Side
    ensures { result ≡ source_of a b which }
{
    half(if which < 2 { a } else { b }, which % 2)
}

fn from_two<level l>(
    l: &mut Lowerer,
    indices: List<'_, u32>,
    made: Side,
    a: Side,
    b: Side,
    sources: (u32, u32),
) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old a × SideExists l.old b }
    requires fit { Fits made a b × (made.count / 2 ≤ length indices) }
    requires named { AreSources indices (made.count / 2) sources }
    ensures meaning { WeavesHalf l.old l.new indices made a b sources result }
    ensures exists { YieldsExisting l.old l.new result × (result.ty ≡ two_words) }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let part = of_result(made);
    let (count, size) = (part.count, part.lane.size);
    let first = mask(indices.copy(), sources.0 * count, count, size);
    let second = mask(indices, sources.1 * count, count, size);
    let left = packed(l, source(a, b, sources.0).value);
    let right = packed(l, source(a, b, sources.1).value);
    let woven = weave(l, size, left, first, right, second);
    unpacked(l, woven)
}
