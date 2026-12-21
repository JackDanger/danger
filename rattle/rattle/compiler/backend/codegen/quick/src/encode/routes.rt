// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Leaves out a jump that only comes after another jump, and sends what came to it on.

ghost { from Rattle.flat.specs.Internal.Writing.Finished use jump_in };
ghost { from Rattle.flat.specs.Internal.Writing.Ordered use AreAimed, AreInOrder, FollowAtMost };
ghost {
  from Rattle.flat.specs.Internal.Writing.Routed use
    AreRouted, HasSizes, IsSolid, MayDrop, Puts, resolved
};
ghost { from RattleLemmas.Tests use IsTrue };

use crate::encode::{ALWAYS, Jump, Point, UNUSED};
use crate::table::Table;

#[derive(Drop)]
pub struct Routes {
    /// The jumps as they are written. Each has its number for a label.
    pub jumps: Table<Jump>,
    /// Where each of them goes.
    pub targets: Table<Point>,
    /// Where a run goes in place of a jump that is left out.
    finals: Table<Point>,
    /// A jump back comes to it, so it stays.
    are_pinned: Table<bool>,
}

impl Routes {
    pub fn new() -> Routes {
        Routes {
            jumps: Table::new(),
            targets: Table::new(),
            finals: Table::new(),
            are_pinned: Table::new(),
        }
    }

    /// There is one more entry in `self.jumps` after this, for the size of all.
    pub fn find(&mut self, jumps: &Table<Jump>, labels: &Table<Point>, _size: usize)
        requires few { (length jumps.now < 2 ^ 31) × (_size < 2 ^ 31) }
        requires ordered { AreInOrder jumps.now (length jumps.now) _size (length labels.now) }
        requires follow { FollowAtMost labels.now (length jumps.now) }
        requires aimed { AreAimed jumps.now labels.now (length jumps.now) _size }
        ensures { AreRouted jumps.now labels.now _size self.new 0 }
    {
        let count = jumps.len();
        self.jumps.fill(count + 1, super::finish::NO_JUMP);
        self.targets.fill(count, Point { bytes: 0, jumps: 0 });
        self.finals.fill(count + 1, UNUSED);
        self.are_pinned.fill(count + 1, false);
        let mut solid = count;
        for later in 0..count {
            solid = self.route(jumps, labels, _size, count - 1 - later, solid);
        }
    }

    /// `solid` is the first jump after this one that stays. It gives the first from this one on.
    #[inline(always)]
    fn route(
        &mut self,
        jumps: &Table<Jump>,
        labels: &Table<Point>,
        _size: usize,
        index: u32,
        solid: u32,
    ) -> u32
        requires few { (length jumps.now < 2 ^ 31) × (_size < 2 ^ 31) × (index < length jumps.now) }
        requires ordered { AreInOrder jumps.now (length jumps.now) _size (length labels.now) }
        requires follow { FollowAtMost labels.now (length jumps.now) }
        requires aimed { AreAimed jumps.now labels.now (length jumps.now) _size }
        requires routed {
            AreRouted jumps.now labels.now _size self.old (index + 1)
            × IsSolid jumps.now self.old.finals (index + 1) solid
        }
        ensures routed { AreRouted jumps.now labels.now _size self.new index }
        ensures solid { IsSolid jumps.now self.new.finals index result }
    {
        let jump = jumps.item(index);
        let to = labels.item(jump.label);
        if to.jumps <= index {
            self.are_pinned.put(to.jumps, true);
            self.put(index, jump.bytes, jump.condition, to);
            return index;
        }

        let next = at(jump.bytes, index + 1);
        let (end, after) = (self.resolve(jumps, to), self.resolve(jumps, next));
        if jump.condition != ALWAYS && after.jumps != next.jumps {
            self.put(index, jump.bytes, jump.condition ^ 1, after);
        } else if self.may_drop(jumps, labels, index, solid) {
            self.finals.put(index, end);
            self.put(index, jump.bytes, ALWAYS, next);
            return solid;
        } else if end.bytes == jump.bytes && end.jumps == solid {
            self.put(index, jump.bytes, jump.condition, next);
        } else {
            self.put(index, jump.bytes, jump.condition, end);
        }
        index
    }

    /// No code runs into the jump, or only a branch that can be turned.
    #[inline(always)]
    fn may_drop(&self, jumps: &Table<Jump>, labels: &Table<Point>, index: u32, solid: u32) -> bool
        requires sizes { HasSizes jumps.now self.now × (index < length jumps.now) }
        requires ordered { 0 < index → (jump_in jumps.now (index - 1)).label < length labels.now }
        requires follow { FollowAtMost labels.now (length jumps.now) }
        ensures { IsTrue result → MayDrop jumps.now labels.now self.now index solid }
    {
        let jump = jumps.item(index);
        if index == 0 || jump.condition != ALWAYS || self.are_pinned.item(index) {
            return false;
        }
        let before = jumps.item(index - 1);
        if before.bytes != jump.bytes {
            return false;
        } else if before.condition >= ALWAYS {
            return before.condition == ALWAYS;
        }
        let over = labels.item(before.label);
        if over.jumps <= index {
            return false;
        }
        let end = self.resolve(jumps, over);
        end.bytes == jump.bytes && end.jumps == solid
    }

    #[inline(always)]
    fn resolve(&self, jumps: &Table<Jump>, point: Point) -> Point
        requires { HasSizes jumps.now self.now × (point.jumps ≤ length jumps.now) }
        ensures { result ≡ resolved jumps.now self.now.finals point }
    {
        let last = self.finals.item(point.jumps);
        if last.bytes != UNUSED.bytes && jumps.item(point.jumps).bytes == point.bytes {
            last
        } else {
            point
        }
    }

    #[inline(always)]
    fn put(&mut self, index: u32, bytes: usize, condition: u8, target: Point)
        requires { (index < length self.old.jumps) × (index < length self.old.targets) }
        ensures { Puts self.old self.new index bytes condition target }
    {
        self.jumps.put(
            index,
            Jump {
                bytes,
                label: index,
                condition,
                before: 0,
            },
        );
        self.targets.put(index, target);
    }
}

#[inline(always)]
#[total]
fn at(bytes: usize, jumps: u32) -> Point
    ensures { result ≡ record { bytes = bytes; jumps = jumps } }
{
    Point { bytes, jumps }
}
