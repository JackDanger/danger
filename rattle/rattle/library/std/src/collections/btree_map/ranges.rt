// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Going through the entries between two gaps, from both ends.

ghost { from Rattle.std.specs.Collections.RawTree use within };
ghost { from Rattle.std.specs.Collections.Sides use entries_after, keys_after };

use super::leaves::{FIRST, LAST};
use super::position::Path;
use super::runs::Run;
use super::{Position, RawMap};
use crate::vec;
use core::hint::select_unpredictable;
use core::marker::Model;

/// Its parts are in the order of their keys. It goes down from the root for each run, so it needs no stack.
#[derive_where(Clone, Copy)]
pub(super) struct Entries<'a, K, V> {
    front: Run<'a, K, V>,
    map: &'a RawMap<K, V>,
    /// The entries that neither end has taken are between these two gaps.
    start: Position,
    end: Position,
    back: Run<'a, K, V>,
    /// Whether the back has taken all of `front`. After that it takes only half, since both ends may be in use.
    has_met: bool,
}

impl<'a, K, V> Model for Entries<'a, K, V> {
    ghost Value = { List (K × V) };
    ghost Entries = { λ front map start end back _. front ++ (within map.now start.field-0 end.field-0 ++ back) };
}

impl<'a, K, V> Entries<'a, K, V> {
    #[inline(always)]
    pub(super) fn new(map: &'a RawMap<K, V>) -> Self
        ensures { result ≡ map.now.entries }
    {
        let (front, start) = map.end_run(FIRST);
        Entries::of_parts(front, map, start, Position::last(), Run::empty())
    }

    #[inline(always)]
    pub(super) fn between(map: &'a RawMap<K, V>, start: Position, end: Position) -> Self
        ensures { result ≡ within map.now start.field-0 end.field-0 }
    {
        if map.root.children.len() > 0 {
            return Entries::of_parts(Run::empty(), map, start, end, Run::empty());
        }
        let (leaf, path) = (&map.root.entries, Path::root());
        let count = leaf.len();
        let front = Run::new(leaf, path.index_of(start, count), path.index_of(end, count));
        Entries::of_parts(front, map, end, end, Run::empty())
    }

    #[inline(always)]
    pub(super) fn of_parts(
        front: Run<'a, K, V>,
        map: &'a RawMap<K, V>,
        start: Position,
        end: Position,
        back: Run<'a, K, V>,
    ) -> Self
        ensures { result ≡ front ++ (within map.now start.field-0 end.field-0 ++ back) }
    {
        Entries {
            front,
            map,
            start,
            end,
            back,
            has_met: false,
        }
    }

    /// Every entry comes by way of `front`, so an optimizer makes an inner loop of each run, and can vectorize that.
    /// No call borrows a field, so they can all stay in registers.
    #[inline(always)]
    pub(super) fn next(&mut self) -> Option<(&'a K, &'a V)>
        ensures { specs.iter.YieldsFirstBy specs.btree.both_now self.old result self.new }
    {
        loop {
            if let Some(entry) = self.front.next() {
                return Some(entry);
            }
            if self.start.0 < self.end.0 {
                (self.front, self.start) = self.map.first_run(self.start, self.end);
            } else if self.back.is_empty() {
                return None;
            } else {
                (self.front, self.back) = (self.back, Run::empty());
            }
        }
    }

    #[inline(always)]
    pub(super) fn next_back(&mut self) -> Option<(&'a K, &'a V)>
        ensures { specs.iter.YieldsLastBy specs.btree.both_now self.old result self.new }
    {
        loop {
            if let Some(entry) = self.back.next_back() {
                return Some(entry);
            }
            if self.start.0 < self.end.0 {
                (self.back, self.end) = self.map.last_run(self.start, self.end);
            } else if !self.has_met {
                self.has_met = true;
                (self.back, self.front) = (self.front, Run::empty());
                return self.back.next_back();
            } else if self.front.is_empty() {
                return None;
            } else {
                self.back = self.front.give_half();
            }
        }
    }
}

/// A run is part of a leaf, or one entry of another node. Each comes with the gap between it and the rest.
impl<K, V> RawMap<K, V> {
    #[inline(never)]
    fn first_run(&self, start: Position, end: Position) -> (Run<'_, K, V>, Position)
        requires { start.field-0 < end.field-0 }
        ensures { within self.now start.field-0 end.field-0 ≡ result.0 ++ within self.now result.1.field-0 end.field-0 }
        ensures moves { start.field-0 < result.1.field-0 }
    {
        let (mut node, mut path, mut until) = (&self.root, Path::root(), end);
        loop {
            let count = node.entries.len();
            // Unlike `index_of`, this doesn't wait for the count. Past an inner node's last child, the run is empty.
            let digit = path.digit_of(start);
            if node.children.len() as u64 <= digit {
                let from = digit.min(count as u64) as usize;
                let to = path.index_of(end, count);
                return (Run::new(&node.entries, from, to), until);
            }
            let index = digit as usize;
            path = path.to_child(index);
            // Only the last child has no entry after it.
            until = select_unpredictable(index < count, path.last(), until);
            if until.0 == start.0 {
                return (Run::new(&node.entries, index, index + 1), start.after());
            }
            node = vec::at(&node.children, index);
        }
    }

    /// A walk often takes only the map's last entry, so that needs no call.
    #[inline(always)]
    fn last_run(&self, start: Position, end: Position) -> (Run<'_, K, V>, Position)
        requires { start.field-0 < end.field-0 }
        ensures {
            within self.now start.field-0 end.field-0 ≡ within self.now start.field-0 result.1.field-0 ++ result.0
        }
        ensures moves { result.1.field-0 < end.field-0 }
    {
        if end.0 == Position::last().0 {
            let (run, gap) = self.end_run(LAST);
            if start.0 <= gap.0 {
                return (run, gap);
            }
        }
        self.find_last_run(start, end)
    }

    #[inline(never)]
    fn find_last_run(&self, start: Position, end: Position) -> (Run<'_, K, V>, Position)
        requires { start.field-0 < end.field-0 }
        ensures {
            within self.now start.field-0 end.field-0 ≡ within self.now start.field-0 result.1.field-0 ++ result.0
        }
        ensures moves { result.1.field-0 < end.field-0 }
    {
        let (mut node, mut path) = (&self.root, Path::root());
        loop {
            let count = node.entries.len();
            let index = path.index_of(end, count);
            if node.children.len() == 0 {
                let from = path.index_of(start, count);
                return (Run::new(&node.entries, from, index), path.first());
            }
            if path.after(index).0 == end.0 {
                return (Run::new(&node.entries, index - 1, index), end.before());
            }
            node = vec::at(&node.children, index);
            path = path.to_child(index);
        }
    }

    #[inline(always)]
    pub(crate) fn first_keys(&self) -> (&[K], Position)
        ensures { specs.btree.keys self.now.entries ≡ result.0.now ++ keys_after self.now result.1.field-0 }
    {
        let (run, gap) = self.end_run(FIRST);
        (run.keys(), gap)
    }

    #[inline(never)]
    pub(crate) fn next_keys(&self, gap: Position) -> (&[K], Position)
        ensures { keys_after self.now gap.field-0 ≡ result.0.now ++ keys_after self.now result.1.field-0 }
        ensures ends { length result.0.now ≡ 0 → keys_after self.now result.1.field-0 ≡ [] }
    {
        let (run, gap) = self.refilled(Run::empty(), gap);
        (run.keys(), gap)
    }

    /// Takes a run and the gap that follows it. If the run is empty, it moves on to the next one.
    #[inline(always)]
    pub(super) fn refilled<'a>(
        &'a self,
        mut run: Run<'a, K, V>,
        mut gap: Position,
    ) -> (Run<'a, K, V>, Position)
        ensures { run ++ entries_after self.now gap.field-0 ≡ result.0 ++ entries_after self.now result.1.field-0 }
        ensures ends { length result.0 ≡ 0 → entries_after self.now result.1.field-0 ≡ [] }
    {
        while run.is_empty() && !gap.is_last() {
            (run, gap) = self.first_run(gap, Position::last());
        }
        (run, gap)
    }
}

impl<K: Ord, V> RawMap<K, V> {
    /// Compares each key with the next, and counts them.
    pub(crate) fn is_valid(&self) -> bool
        ensures {
            let is_valid = specs.raw_tree.IsValid K-Ord.cmp self.now in
            (result ≡ true → is_valid) × (is_valid → result ≡ true)
        }
    {
        let mut entries = Entries::new(self);
        let mut left = self.len;
        let Some(mut last) = entries.next() else {
            return left == 0
        };
        while left > 0 {
            left -= 1;
            let Some(next) = entries.next() else {
                return left == 0
            };
            if !K::cmp(last.0, next.0).is_lt() {
                return false;
            }
            last = next;
        }
        false
    }
}
