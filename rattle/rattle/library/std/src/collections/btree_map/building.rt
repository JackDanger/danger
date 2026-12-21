// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Making a whole map at once, a leaf at a time.

ghost { from Rattle.std.specs.Collections.Nodes.Balance use IsBalanced };
ghost {
  from Rattle.std.specs.Collections.Nodes.Merge use
    Advances, Building, Compares, Counts, Extends, Grows, IsReady, IsSubtree, Overflows, built,
    with_next
};
ghost { from Rattle.std.specs.Collections.Nodes use shape_of };

use super::RawMap;
use super::editing::SLACK;
use super::node::{LEAST, MOST, Node};
use super::room::step_for;
use super::row::{Row, Taking};
use super::search::NO_TREND;
use super::sifting::deduped;
use crate::alloc::sum;
use crate::collections::ord_key::Order;
use crate::slice::Sort;
use crate::vec::{self, IntoIter, Vec};
use core::cmp::Ordering;
use core::marker::Model;
use core::mem;

/// What a node at the end keeps as it splits.
const KEPT: usize = MOST - LEAST - SLACK;

/// A run of this many entries is worth keeping as a leaf.
pub(super) const LONG: usize = 2 * LEAST;

impl<K: Ord + Drop, V: Drop> RawMap<K, V> {
    /// The last of equal keys stays.
    #[partial]
    #[never_panics]
    pub(crate) fn from_entries(mut entries: Vec<(K, V)>) -> RawMap<K, V>
        ensures value { specs.raw_tree.IsValid K-Ord.cmp result }
        ensures holds { specs.built.HoldsLasts K-Ord.cmp entries result.entries }
    {
        entries.as_mut_slice().sort_by(
            |one: &(K, V), other: &(K, V)| -> Ordering
                ensures { result ≡ K-Ord.cmp one.now.0 other.now.0 }
            { K::cmp(&one.0, &other.0) },
        );
        RawMap::from_sorted(deduped(entries))
    }
}

impl<K: Drop, V: Drop> RawMap<K, V> {
    /// The same, for a comparison that has no laws.
    #[partial]
    pub(crate) fn from_unsorted<O: Order<K>>(mut entries: Vec<(K, V)>, order: O) -> RawMap<K, V> {
        sort_by_keys(entries.as_mut_slice(), order);
        RawMap::from_rising(entries, order)
    }

    /// The same, for entries that are in order already.
    #[partial]
    #[inline]
    pub(crate) fn from_rising<O: Order<K>>(mut entries: Vec<(K, V)>, order: O) -> RawMap<K, V> {
        entries.dedup_by(|later, kept| {
            let is_equal = order.compare(&kept.0, &later.0).is_eq();
            if is_equal {
                mem::swap(later, kept);
            }
            is_equal
        });
        RawMap::from_sorted(entries)
    }

    /// The same, for entries that fit in a leaf. It needs no vector.
    #[partial]
    #[never_panics]
    #[inline]
    pub(crate) fn from_few<O: Order<K>, const N: usize>(
        mut entries: [(K, V); N],
        order: O,
    ) -> RawMap<K, V>
        requires { length entries ≤ 63 }
        ensures {
            (cmp : _) → Compares O-Order.gives cmp
            → specs.raw_tree.IsValid cmp result × specs.built.HoldsLasts cmp entries result.entries
        }
    {
        sort_by_keys(entries.as_mut_slice(), order);
        let mut leaf = Row::with_capacity(N);
        for entry in entries {
            let len = leaf.len();
            if len > 0 && order.compare(leaf.at(len - 1).0, &entry.0).is_eq() {
                leaf.pop_last();
            }
            leaf.push(entry);
        }
        RawMap::of_leaf(leaf)
    }

    #[inline]
    fn from_sorted(entries: Vec<(K, V)>) -> RawMap<K, V>
        ensures value { (cmp : _) → specs.btree.Ascends cmp entries → specs.raw_tree.IsValid cmp result }
        ensures all { result.entries ≡ entries }
    {
        let mut source = entries.into_iter();
        let mut map = RawMap::of_leaf(next_leaf(&mut source));
        while let Some(before) = source.next() {
            let leaf = next_leaf(&mut source);
            map.push_leaf(before, leaf);
        }
        map
    }

    #[inline]
    fn of_leaf(leaf: Row<K, V>) -> RawMap<K, V>
        requires { length leaf ≤ 63 }
        ensures { (result.entries ≡ leaf) × Counts result }
    {
        RawMap {
            len: leaf.len(),
            root: Node::of_leaf(leaf),
            insertions: NO_TREND,
            removals: NO_TREND,
        }
    }

    /// Adds an entry at the end, and then a leaf's.
    #[inline(never)]
    pub(super) fn push_leaf(&mut self, before: (K, V), leaf: Row<K, V>)
        requires { length leaf ≤ 63 }
        ensures value { Extends self.old self.new (before ∷ leaf) }
        ensures fits { self.new.len < 2 ^ 64 }
    {
        self.len = sum(self.len, leaf.len() + 1);
        if let Some((middle, upper)) = self.root.push_leaf(before, leaf) {
            self.root.add_level(middle, upper);
        }
    }
}

#[partial]
#[never_panics]
#[inline]
fn sort_by_keys<K, V, O: Order<K>>(entries: &mut [(K, V)], order: O)
    ensures {
        (cmp : _) → Compares O-Order.gives cmp
        → let kept = specs.nodes.lasts cmp entries.new in
          specs.btree.Ascends cmp kept × specs.built.HoldsLasts cmp entries.old kept
    }
{
    entries.sort_by(
        move |one: &(K, V), other: &(K, V)| -> Ordering
            ensures { O-Order.gives (record { now = one.now.0 }, record { now = other.now.0 }) result }
        { order.compare(&one.0, &other.0) },
    );
}

impl<K: Drop, V: Drop> Node<K, V> {
    #[inline]
    fn of_leaf(entries: Row<K, V>) -> Node<K, V>
        ensures all { (result.all ≡ entries) × (result.entry_count ≡ length entries) }
        ensures shape { IsBalanced 0 (shape_of result) }
    {
        Node {
            entries,
            children: Vec::new(),
        }
    }

    /// It returns what doesn't fit: an entry for its parent, and a sibling.
    fn push_leaf(&mut self, before: (K, V), mut leaf: Row<K, V>) -> Option<((K, V), Node<K, V>)>
        requires { IsSubtree self.old × length leaf ≤ 63 }
        ensures all { with_next self.new result ≡ self.old.all ++ before ∷ leaf }
        ensures shape {
            (height : ℕ) → IsBalanced height (shape_of self.old) → Overflows height self.old self.new result
        }
    {
        let len = self.entries.len();
        if self.children.len() > 0 {
            let (middle, upper) = vec::at_mut(&mut self.children, len).push_leaf(before, leaf)?;
            self.entries.push(middle);
            self.children.push(upper);
            return self.split(MOST, KEPT);
        }
        if len + leaf.len() >= MOST {
            let (middle, upper) = even_out(&mut self.entries, before, leaf);
            return Some((middle, Node::of_leaf(upper)));
        }
        self.entries.push(before);
        self.entries.append(&mut leaf);
        None
    }
}

/// Moves entries from one of two leaves to the other, if that is sparse. Neither needs more than a node's room.
#[inline]
fn even_out<K: Drop, V: Drop>(
    lower: &mut Row<K, V>,
    mut middle: (K, V),
    mut upper: Row<K, V>,
) -> ((K, V), Row<K, V>)
    requires { length lower.old ≤ 63 × length upper ≤ 63 × 63 ≤ length lower.old + length upper }
    ensures all { lower.new ++ result.0 ∷ result.1 ≡ lower.old ++ middle ∷ upper }
    ensures lower { 15 ≤ length lower.new × length lower.new ≤ 63 }
    ensures upper { 15 ≤ length result.1 × length result.1 ≤ 63 }
{
    if upper.len() < LEAST {
        let mut rest = lower.split_off(KEPT + 1, MOST + 1);
        rest.push(middle);
        rest.append(&mut upper);
        return (unsafe { lower.pop_last().unwrap_unchecked() }, rest);
    }
    for _ in lower.len()..LEAST {
        lower.push(middle);
        middle = unsafe { upper.pop_first().unwrap_unchecked() };
    }
    (middle, upper)
}

#[inline(never)]
fn next_leaf<K: Drop, V: Drop>(source: &mut IntoIter<(K, V)>) -> Row<K, V>
    ensures { (source.old ≡ result ++ source.new) × length result ≤ 63 }
{
    let width = width_for(source.len());
    Row::collect(source, width, room_for(width, mem::size_of::<(K, V)>()))
}

/// How many of the entries that are left go in the next leaf. The last two share, so that neither is sparse.
#[inline]
fn width_for(left: usize) -> usize
    ensures { result ≤ 63 × result ≤ left }
{
    if left <= MOST {
        left
    } else {
        MOST.min(left / 2)
    }
}

/// Any but a small leaf gets one of the capacities that a row grows through.
#[inline]
fn room_for(width: usize, size: usize) -> usize
    requires { width ≤ 63 }
    ensures { width ≤ result }
{
    if width > 2 * LEAST {
        step_for(width, size)
    } else {
        width
    }
}

#[inline]
fn row_for<K, V>(width: usize) -> Row<K, V>
    requires { width ≤ 63 }
    ensures { result ≡ [] }
{
    Row::with_capacity(room_for(width, mem::size_of::<(K, V)>()))
}

/// A map that gets its entries a few at a time, in order.
#[derive(Drop)]
pub(super) struct Builder<K, V> {
    map: RawMap<K, V>,
    /// The latest entries. They join the map when there are `width` of them.
    row: Row<K, V>,
    width: usize,
    /// Only speed rests on this count.
    expected: usize,
}

impl<K, V> Model for Builder<K, V> {
    ghost Value = { Building K V };
    ghost Builder = { λ map row width _. record { map = map; row = row; width = width } };
}

impl<K: Drop, V: Drop> Builder<K, V> {
    #[inline]
    pub(super) fn new(expected: usize) -> Self
        ensures { (built result ≡ []) × IsReady result }
    {
        let width = width_for(expected);
        Builder {
            map: RawMap::new(),
            row: row_for(width),
            width,
            expected,
        }
    }

    /// Adds some of the least entries of two runs.
    #[inline]
    pub(super) fn merge<O: Order<K>>(
        &mut self,
        old: &mut Taking<K, V>,
        new: &mut Taking<K, V>,
        order: O,
    )
        requires { IsReady self.old × 0 < length old.old × 0 < length new.old }
        ensures grows { Grows self.old self.new }
        ensures shrinks { length old.new ≤ length old.old × length new.new ≤ length new.old }
        ensures merges {
            (cmp : _) → Compares O-Order.gives cmp → Advances cmp (built self.old) (built self.new) old new
        }
    {
        if self.row.len() >= self.width {
            self.width = next_row(&mut self.map, &mut self.row, self.expected).max(1);
        }
        let room = self.width - self.row.len();
        self.row.merge(old, new, room, order);
    }

    /// A long run stays where it is, as a leaf, unless the map is small.
    #[inline]
    pub(super) fn append(&mut self, mut run: Row<K, V>)
        requires { IsReady self.old × 0 < length run × length run ≤ 63 }
        ensures value { built self.new ≡ built self.old ++ run }
        ensures grows { Grows self.old self.new }
    {
        if run.len() < LONG || self.expected <= 2 * MOST {
            if self.row.len() + run.len() > self.width {
                self.width = next_row(&mut self.map, &mut self.row, self.expected);
            }
            return self.row.append(&mut run);
        }

        // One entry goes between the leaves. It is often the one that was there before.
        if self.row.len() > 1 {
            self.width = next_row(&mut self.map, &mut self.row, self.expected);
        }
        let before = match self.row.pop_last() {
            Some(only) => only,
            None => unsafe { run.pop_first().unwrap_unchecked() },
        };
        self.map.push_leaf(before, run);
    }

    #[inline]
    pub(super) fn finish(self) -> RawMap<K, V>
        requires { IsReady self }
        ensures { (result.entries ≡ built self) × Counts result }
    {
        let Builder {
            mut map,
            mut row,
            width: _,
            expected: _,
        } = self;
        next_row(&mut map, &mut row, 0);
        map
    }
}

/// Moves a builder's row to its map, and returns the width of the next.
#[inline(never)]
fn next_row<K: Drop, V: Drop>(map: &mut RawMap<K, V>, row: &mut Row<K, V>, expected: usize) -> usize
    requires { Counts map.old × length row.old ≤ 63 }
    ensures moves { (map.new.entries ≡ map.old.entries ++ row.old) × (row.new ≡ []) }
    ensures fits { Counts map.new × map.new.len < 2 ^ 64 × result ≤ 63 }
{
    let width = width_for(expected.saturating_sub(sum(map.len(), row.len())));
    let mut leaf = mem::replace(row, row_for(width));
    if map.is_empty() {
        *map = RawMap::of_leaf(leaf);
    } else if let Some(before) = leaf.pop_first() {
        map.push_leaf(before, leaf);
    }
    width
}
