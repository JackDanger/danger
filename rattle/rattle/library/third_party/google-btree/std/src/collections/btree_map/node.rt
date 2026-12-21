// Copyright 2014 Google Inc.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
// http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.
// Modified by Anthropic, 2026-12-14

//! A node of the tree, and the changes of shape that keep its entries in the same order.

ghost {
  from Rattle.std.specs.Collections.Nodes.Balance use
    AreLevel, CanCut, CanMerge, Dents, HasAtLeast, HasAtMost, IsDented, IsEven, IsForked, IsFull,
    IsInner, IsSettled, IsTree, Loses, Mends, Merges, MergesChildren, NeedsRefill, Refills, Settles,
    Shrinks, SplitsChild
};
ghost { from Rattle.std.specs.Collections.Nodes use shape_of };

use super::row::Row;
use crate::alloc::out_of_memory;
use crate::vec::{self, Vec};
use core::marker::Model;
use core::mem;
use core::ops::DerefSliceMut;

/// The most entries that a node keeps. With one more, it splits.
pub(crate) const MOST: usize = 63;

/// The fewest entries that a node below the root keeps. With fewer, it merges.
pub(super) const LEAST: usize = 15;

/// What a node usually keeps as it splits.
pub(super) const HALF: usize = 32;

/// A leaf has no children, and any other node has one before each entry and one after the last. Every leaf is
/// at the same depth. A change breaks that for a moment, so `RawMap` has the invariant.
pub(super) struct Node<K, V> {
    pub(super) entries: Row<K, V>,
    pub(super) children: Vec<Node<K, V>>,
}

impl<K, V> Model for Node<K, V> {
    ghost Value = { specs.nodes.Node K V };
    ghost Node = { λ entries children. specs.nodes.node entries children };
    ghost any = { specs.nodes.node [] [] };
}

unsafe impl<#[may_dangle] K: Drop, #[may_dangle] V: Drop> Drop for Node<K, V> {
    ghost dropped = { λ it. specs.dropping.AllEntries it.all K-Drop.dropped V-Drop.dropped };

    /// It stays a call, to keep each place that drops a map small.
    #[inline(never)]
    fn drop(&mut self)
        total_if {
            (it : K × V) → specs.nodes.MayHold self it
            → K-Drop.drop-total_if this-call it.0 × V-Drop.drop-total_if this-call it.1
        }
        panics_only_if {
            (it : K × V) × specs.nodes.MayHold self it
            × (K-Drop.drop-allows this-call it.0 panic ⊎ V-Drop.drop-allows this-call it.1 panic)
        }
        spec defaults {
            record {
                ends = λ bounds it _. ((bounds.0).0 it.0, (bounds.1.0).0 it.1);
                panics = λ (it, _, cause). elim cause [
                    | inl key ↦ inl (inl (it.0, key))
                    | inr value ↦ inr (inl (inl (it.1, value)))
                ];
            }
        };
}

impl<K, V> Node<K, V> {
    pub(super) const fn new() -> Node<K, V>
        ensures empty { result.all ≡ [] }
        ensures shape { IsTree (shape_of result) }
    {
        Node {
            entries: Row::new(),
            children: Vec::new(),
        }
    }

    #[inline]
    pub(super) fn is_too_full(&self) -> bool
        ensures { result ≡ ltb 63 self.now.entry_count }
    {
        self.entries.len() > MOST
    }

    /// If it has more than `most` entries, it keeps the first `kept`, and returns the next and a node of the others.
    pub(super) fn split(&mut self, most: usize, kept: usize) -> Option<((K, V), Node<K, V>)>
        requires { CanCut most kept }
        ensures keeps { specs.nodes.Splits self.old self.new result }
        ensures shape { specs.nodes.IsSplit most kept self.old self.new result }
    {
        if self.entries.len() <= most {
            return None;
        }

        let start = kept + 1;
        let entries = self.entries.split_off(start, room_after(kept));
        let children = tail(&mut self.children, start, MOST + 2);
        let middle = unsafe { self.entries.pop_last().unwrap_unchecked() };
        Some((middle, Node { entries, children }))
    }

    /// Splits the child if it has more than `most` entries, and returns whether it did.
    pub(super) fn split_child(&mut self, index: usize, most: usize, kept: usize) -> bool
        requires inside { IsInner (shape_of self.old) × index ≤ self.old.entry_count }
        requires cut { CanCut most kept }
        ensures keeps { self.new.all ≡ self.old.all }
        ensures inner { IsInner (shape_of self.new) }
        ensures splits { result ≡ true → SplitsChild index most kept (shape_of self.old) (shape_of self.new) }
        ensures stays {
            result ≡ false
            → (shape_of self.new ≡ shape_of self.old)
              × HasAtMost index most (shape_of self.old)
        }
    {
        let Some((middle, upper)) = vec::at_mut(&mut self.children, index).split(most, kept) else {
            return false;
        };
        self.entries.insert_seldom(index, middle);
        self.children.insert(index + 1, upper);
        true
    }

    /// Splits a root that is too full, under a new one. It takes over 2^41 entries to outgrow a `Position`.
    pub(super) fn grow(&mut self, kept: usize)
        requires full { IsEven (shape_of self.old) × (self.old.entry_count ≡ 64) }
        requires cut { CanCut 63 kept }
        ensures keeps { self.new.all ≡ self.old.all }
        ensures shape { IsTree (shape_of self.new) }
        ensures splits { specs.places.IsSplitRoot kept (shape_of self.old) (shape_of self.new) }
    {
        if self.first_leaf().1.is_longest() {
            out_of_memory();
        }
        let entries = mem::replace(&mut self.entries, Row::new());
        let children = mem::replace(&mut self.children, Vec::new());
        self.children.push(Node { entries, children });
        self.split_child(0, MOST, kept);
    }

    /// Puts a root and its sibling under a new one. It takes over 2^41 entries to outgrow a `Position`.
    #[inline(never)]
    pub(super) fn add_level(&mut self, middle: (K, V), upper: Node<K, V>)
        requires { (height : ℕ) × IsFull height (shape_of self.old) × IsFull height (shape_of upper) }
        ensures all { self.new.all ≡ self.old.all ++ middle ∷ upper.all }
        ensures shape { IsTree (shape_of self.new) }
    {
        if self.first_leaf().1.is_longest() {
            out_of_memory();
        }
        let entries = mem::replace(&mut self.entries, Row::new());
        let children = mem::replace(&mut self.children, Vec::new());
        self.entries.push(middle);
        self.children.push(Node { entries, children });
        self.children.push(upper);
    }
}

impl<K: Drop, V: Drop> Node<K, V> {
    fn merge(&mut self, middle: (K, V), upper: Node<K, V>)
        requires { CanMerge (shape_of self.old) (shape_of upper) }
        ensures keeps { self.new.all ≡ self.old.all ++ middle ∷ upper.all }
        ensures shape { Merges (shape_of self.old) (shape_of upper) (shape_of self.new) }
    {
        let Node {
            mut entries,
            mut children,
        } = upper;
        self.entries.insert_seldom(self.entries.len(), middle);
        self.entries.append(&mut entries);
        self.children.append(&mut children);
    }

    /// Makes one child of the entry and the two children beside it.
    fn merge_children(&mut self, index: usize)
        requires { AreLevel index (shape_of self.old) × index < self.old.entry_count }
        ensures keeps { self.new.all ≡ self.old.all }
        ensures inner { IsInner (shape_of self.new) }
        ensures shape { MergesChildren index (shape_of self.old) (shape_of self.new) }
    {
        let middle = self.entries.remove_seldom(index);
        let upper = self.children.remove(index + 1);
        vec::at_mut(&mut self.children, index).merge(middle, upper);
    }

    /// Merges a child with a sibling, or with half of a large one. It returns where the result is.
    #[inline(never)]
    pub(super) fn refill(&mut self, index: usize) -> usize
        requires { NeedsRefill index (shape_of self.old) }
        ensures keeps { self.new.all ≡ self.old.all }
        ensures shape { Refills index (shape_of self.old) result (shape_of self.new) }
    {
        let is_split = self.split_child(if index == 0 { 1 } else { index - 1 }, MOST - LEAST, HALF);
        let lower = if index == 0 || is_split {
            index
        } else {
            index - 1
        };
        self.merge_children(lower);
        lower
    }

    /// Refills a child that has lost an entry, if it needs that.
    #[inline]
    pub(super) fn mend(&mut self, index: usize)
        requires { (height : ℕ) × IsDented index height (shape_of self.old) }
        ensures keeps { self.new.all ≡ self.old.all }
        ensures shape { Mends index (shape_of self.old) (shape_of self.new) }
    {
        if self.is_sparse(index) {
            self.refill(index);
        }
    }

    #[inline]
    pub(super) fn is_sparse(&self, index: usize) -> bool
        ensures sparse { result ≡ true → HasAtMost index 14 (shape_of self.now) }
        ensures full { result ≡ false → HasAtLeast index 15 (shape_of self.now) }
    {
        index < self.children.len() && vec::at(&self.children, index).entries.len() < LEAST
    }

    /// Replaces a root that has no entry by its child, and returns whether it did.
    #[inline]
    pub(super) fn shrink(&mut self) -> bool
        ensures keeps { self.new.all ≡ self.old.all }
        ensures shape { Shrinks (shape_of self.old) result (shape_of self.new) }
    {
        if self.entries.len() > 0 || self.children.len() == 0 {
            return false;
        }
        *self = self.children.swap_remove(0);
        true
    }

    pub(super) fn pop_last(&mut self) -> Option<(K, V)>
        requires { (height : ℕ) × IsSettled height (shape_of self.old) }
        ensures pops { specs.nodes.PopsLast self.old.all self.new.all result }
        ensures settled { Settles IsSettled (shape_of self.old) (shape_of self.new) }
        ensures absent { result ≡ None → shape_of self.new ≡ shape_of self.old }
        ensures balanced { IsForked (shape_of self.old) → Loses (shape_of self.old) (shape_of self.new) }
    {
        if self.children.len() == 0 {
            return self.entries.pop_last();
        }
        let index = self.entries.len();
        let entry = vec::at_mut(&mut self.children, index).pop_last()?;
        if index > 0 {
            self.mend(index);
        }
        Some(entry)
    }
}

impl<#[may_dangle] K: Drop, #[may_dangle] V: Drop> Node<K, V> {
    /// Drops the entries in the order of their keys, which dropping the node doesn't.
    pub(super) fn clear(&mut self)
        ensures empty { self.new ≡ specs.nodes.node [] [] }
        ensures drops { specs.dropping.AllEntries self.old.all K-Drop.dropped V-Drop.dropped }
        total_if {
            (it : K × V) → specs.nodes.MayHold self.old it
            → K-Drop.drop-total_if this-call it.0 × V-Drop.drop-total_if this-call it.1
        }
        panics_only_if {
            (it : K × V) × specs.nodes.MayHold self.old it
            × (K-Drop.drop-allows this-call it.0 panic ⊎ V-Drop.drop-allows this-call it.1 panic)
        }
    {
        let Node { entries, children } = self;
        let nodes = children.deref_mut();
        let mut index = 0;
        while index < nodes.len() {
            nodes[index].clear();
            if let Some(_entry) = entries.pop_first() {}
            index += 1;
        }
        *entries = Row::new();
        children.truncate(0);
    }
}

/// Removes one of a node's own entries. The one before it in order takes its place, if that is in a child.
pub(super) fn take_own<K: Drop, V: Drop>(
    entries: &mut Row<K, V>,
    children: &mut Vec<Node<K, V>>,
    index: usize,
) -> (K, V)
    requires inside { index < length entries.old }
    requires even { IsEven (shape_of (specs.nodes.node entries.old children.old)) }
    ensures value { specs.vec.get_elem? entries.old index ≡ Some result }
    ensures rest {
        specs.nodes.in_order entries.new children.new ≡ specs.nodes.replacing index None entries.old children.old
    }
    ensures shape {
        Dents index (shape_of (specs.nodes.node entries.old children.old))
            (shape_of (specs.nodes.node entries.new children.new))
    }
{
    if children.len() == 0 {
        return entries.remove_seldom(index);
    }
    let before = unsafe { vec::at_mut(children, index).pop_last().unwrap_unchecked() };
    entries.replace(index, before)
}

/// The capacity of a split's upper part. That of an even split may never fill, so it starts smaller.
#[inline]
pub(super) fn room_after(kept: usize) -> usize
    ensures { 48 ≤ result × result ≤ 64 }
{
    if kept > HALF {
        MOST + 1
    } else {
        HALF + HALF / 2
    }
}

/// Moves out what follows the first `kept` elements. If there is any, it gets this capacity.
fn tail<T>(all: &mut Vec<T>, kept: usize, capacity: usize) -> Vec<T>
    ensures front { all.new ≡ take kept all.old }
    ensures rest { result ≡ drop kept all.old }
{
    if all.len() <= kept {
        return Vec::new();
    }
    let mut rest = Vec::with_capacity(capacity);
    unsafe { Vec::move_tail(all, kept, &mut rest) };
    rest
}
