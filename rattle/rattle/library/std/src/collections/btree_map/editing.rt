// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a tree does with no comparison.

ghost {
  from Rattle.std.specs.Collections.Nodes.Balance use
    CanCut, Gains, IsBalanced, IsEven, IsFirm, IsLoose, IsRagged, IsTree, Loses, Settles
};
ghost { from Rattle.std.specs.Collections.Nodes use shape_of };

use super::node::{HALF, LEAST, MOST, Node, take_own};
use super::position::Position;
use crate::alloc::sum;
use crate::collections::focus::Held;
use crate::vec::{self, Vec};
use core::slice::checked_index_mut;

impl<K, V> Node<K, V> {
    pub(super) fn hold_at(&mut self, position: Position) -> Option<Held<'_, K, V>>
        ensures keys { specs.btree.keys self.new.all ≡ specs.btree.keys self.old.all }
        ensures shape { shape_of self.new ≡ shape_of self.old }
        ensures lends {
            (levels index : ℕ) → specs.places.IsAt levels (shape_of self.old) position.field-0 index
            → (it : _) × (result ≡ Some it) × specs.raw_tree.IsHeldAt self.old.all self.new.all index it
        }
    {
        let mut node = self;
        let (mut digit, mut rest) = position.split();
        while rest.0 != 0 && digit < node.children.len() {
            node = vec::at_mut(&mut node.children, digit);
            (digit, rest) = rest.split();
        }
        if digit == 0 || digit > node.entries.len() {
            return None;
        }
        Some(node.entries.hold(digit - 1))
    }

    /// Panics if no entry has the position.
    pub(super) fn remove_at(&mut self, position: Position) -> (K, V)
    where
        K: Drop,
        V: Drop,
        requires { IsFirm (shape_of self.old) }
        ensures loses { specs.nodes.LosesOne self.old.all self.new.all result }
        ensures shape { Loses (shape_of self.old) (shape_of self.new) }
        ensures takes {
            (levels index : ℕ) → specs.places.IsAt levels (shape_of self.old) position.field-0 index
            → specs.entries.TakesAt self.old.all self.new.all index result
        }
        panics_only_if { specs.places.NamesNone (shape_of self.old) position.field-0 ⊎ bounds-panic }
    {
        let (digit, rest) = position.split();
        core::assert!(digit <= self.entries.len());
        if rest.0 != 0 {
            let entry = checked_index_mut(self.children.as_mut_slice(), digit).remove_at(rest);
            self.mend(digit);
            return entry;
        }

        core::assert!(0 < digit);
        let index = digit - 1;
        let entry = take_own(&mut self.entries, &mut self.children, index);
        self.mend(index);
        entry
    }
}

impl<K, V> Node<K, V> {
    /// Returns where the entry ends up. This node may end up too full.
    pub(super) fn insert_at(&mut self, gap: Position, entry: (K, V)) -> Position
        requires { IsEven (shape_of self.old) }
        ensures shape { Gains (shape_of self.old) (shape_of self.new) }
        ensures inserts { self.new.all ≡ specs.nodes.inserted_at self.old.all (self.old.rank gap.field-0) entry }
        ensures place {
            (height : ℕ) → height ≤ 9 → self.old.entry_count ≤ 63 → IsBalanced height (shape_of self.old)
            → specs.places.IsPlaced height (shape_of self.new) result.field-0
                (min (self.old.rank gap.field-0) (length self.old.all))
        }
    {
        let (digit, rest) = gap.split();
        let index = digit.min(self.entries.len());
        if index >= self.children.len() {
            self.entries.insert_seldom(index, entry);
            return Position::join(index.wrapping_add(1), Position::first());
        }

        let child = vec::at_mut(&mut self.children, index);
        let position = child.insert_at(rest, entry);
        if !child.is_too_full() {
            return Position::join(index, position);
        }
        let kept = cut_for(position);
        self.split_child(index, MOST, kept);
        after_split(index, kept, position)
    }

    #[partial]
    #[never_panics]
    pub(super) fn count(&self) -> usize
        ensures { result ≡ length self.now.all }
    {
        let (own, children) = (self.entries.len(), self.children.as_slice());
        let (mut index, mut below) = (0, 0);
        while index < children.len() && index <= own {
            below = sum(below, children[index].count());
            index += 1;
        }
        sum(own, below)
    }
}

/// A split's smaller part can lose this many entries, so going back and forth doesn't merge and split each time.
pub(super) const SLACK: usize = 4;

/// How many entries a node that is too full keeps, given the position of its newest. If that is at an end, more
/// will probably follow it, so that side gets the room.
#[inline]
pub(super) fn cut_for(newest: Position) -> usize
    ensures { CanCut 63 result }
{
    let (digit, _) = newest.split();
    if digit <= 1 {
        return LEAST + SLACK;
    }
    if digit > MOST {
        MOST - LEAST - SLACK
    } else {
        HALF
    }
}

/// Where a child's position is in its parent, once that child has split for being too full.
pub(super) fn after_split(index: usize, kept: usize, position: Position) -> Position
    requires { kept ≤ 63 }
    ensures { specs.places.AfterSplit index kept position.field-0 result.field-0 }
{
    let middle = Position::join(kept + 1, Position::first());
    if position.0 < middle.0 {
        return Position::join(index, position);
    }
    Position::join(index.wrapping_add(1), Position(position.0 - middle.0))
}

/// These may leave this node with too few entries, or with none.
impl<K: Drop, V: Drop> Node<K, V> {
    pub(super) fn pop_first(&mut self) -> Option<(K, V)>
        requires { IsFirm (shape_of self.old) }
        ensures yields { specs.iter.YieldsFirst self.old.all result self.new.all }
        ensures shape { Loses (shape_of self.old) (shape_of self.new) }
        ensures absent { result ≡ None → shape_of self.new ≡ shape_of self.old }
    {
        if self.children.len() == 0 {
            return self.entries.pop_first();
        }
        let entry = vec::at_mut(&mut self.children, 0).pop_first();
        self.mend(0);
        entry
    }

    /// Moves out the entries that follow the gap.
    #[partial]
    #[never_panics]
    pub(super) fn split_off(&mut self, gap: Position) -> Node<K, V>
        requires { IsEven (shape_of self.old) }
        ensures parts { self.old.all ≡ self.new.all ++ result.all }
        ensures front { self.new.all ≡ take (self.old.rank gap.field-0) self.old.all }
        ensures kept { Settles IsBalanced (shape_of self.old) (shape_of self.new) }
        ensures moved { Settles IsBalanced (shape_of self.old) (shape_of result) }
    {
        let (digit, rest) = gap.split();
        let index = digit.min(self.entries.len());
        let entries = self.entries.split_off(index, 0);
        if index >= self.children.len() {
            return Node {
                entries,
                children: Vec::new(),
            };
        }

        let first = vec::at_mut(&mut self.children, index).split_off(rest);
        let mut children = self.children.split_off(index + 1);
        children.insert(0, first);
        let mut upper = Node { entries, children };
        self.mend_all();
        upper.mend_all();
        upper
    }

    /// Returns how many entries it kept.
    #[partial]
    #[never_panics]
    pub(super) fn retain<F: FnMut(&K, &mut V) -> bool + Unconditional>(
        &mut self,
        keep: &mut F,
    ) -> usize
        requires { IsEven (shape_of self.old) }
        ensures shape { Settles IsBalanced (shape_of self.old) (shape_of self.new) }
        ensures thins { specs.nodes.Thins self.old.all self.new.all }
        ensures counts { result ≡ length self.new.all }
        ensures sifts { specs.sifting.Sifts F-FnMut.post keep.old self.old.all self.new.all keep.new }
    {
        if self.children.is_empty() {
            self.entries.retain(keep);
            return self.entries.len();
        }

        let entries = &mut self.entries;
        let children = &mut self.children;
        let (mut index, mut below) = (0, 0);
        while index < children.len() {
            let child = vec::at_mut(children, index);
            let mut kept = child.retain(keep);
            if index < entries.len() {
                let (key, value) = entries.at_mut(index);
                if !keep(key, value) {
                    let Some(before) = child.pop_last() else {
                        entries.remove_seldom(index);
                        children.remove(index);
                        continue;
                    };
                    entries.replace(index, before);
                    kept = kept.wrapping_sub(1);
                }
            }
            below = sum(below, kept);
            index += 1;
        }
        let all = sum(entries.len(), below);
        self.mend_all();
        all
    }

    /// Refills each child that needs it. One with no sibling is left to this node's parent.
    #[partial]
    #[never_panics]
    fn mend_all(&mut self)
        requires { (height : ℕ) × IsRagged height (shape_of self.old) }
        ensures keeps { self.new.all ≡ self.old.all }
        ensures shape { Settles IsRagged (shape_of self.old) (shape_of self.new) }
    {
        let mut index = 0;
        while index < self.children.len() && self.children.len() > 1 {
            if self.is_sparse(index) {
                index = self.refill(index);
                vec::at_mut(&mut self.children, index).mend_all();
            } else {
                index += 1;
            }
        }
    }

    #[partial]
    #[never_panics]
    pub(super) fn shrink_all(&mut self)
        requires { (height : ℕ) × height ≤ 9 × IsLoose height (shape_of self.old) }
        ensures keeps { self.new.all ≡ self.old.all }
        ensures shape { IsTree (shape_of self.new) }
    {
        while self.shrink() {}
    }
}
