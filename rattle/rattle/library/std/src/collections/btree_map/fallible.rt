// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Inserting with no abort when memory runs out.
//!
//! `insert` overfills a node and then splits it, which can't stop halfway. This splits the full nodes first, from
//! the top. Each split gets its memory before it moves anything, and leaves a tree of the same entries.

ghost { from Rattle.std.specs.Collections.BTree use lookup };
ghost {
  from Rattle.std.specs.Collections.Nodes.Balance use
    CanCut, IsEven, IsFilled, IsFirm, IsInner, IsTree, SplitsChild, Spreads
};
ghost { from Rattle.std.specs.Collections.Nodes use Divides, shape_of };
ghost { from Rattle.std.specs.Collections.RawTree use Alters, IsValid, KeepsValid, Searches };

use super::by_key::find_mut;
use super::editing::{SLACK, after_split};
use super::node::{HALF, LEAST, MOST, Node, room_after};
use super::row::Row;
use super::{Position, RawMap};
use crate::collections::ord_key::{Key, Order};
use crate::vec::{self, Vec};
use core::mem;

impl<K: Drop, V: Drop> RawMap<K, V> {
    /// As `insert_by`, but it gives the entry back if there is no memory.
    #[inline]
    pub(super) fn try_put_by<O: Order<K>>(
        &mut self,
        key: K,
        value: V,
        order: O,
    ) -> Result<Option<V>, (K, V)>
        ensures puts {
            (old : _) → result ≡ Ok old
            → (cmp : _) → Searches (λ stored. O-Order.gives (record { now = key }, stored)) cmp (cmp key)
            → IsValid cmp self.old
            → (old ≡ lookup (cmp key) self.old.entries)
              × Alters cmp self.old self.new (cmp key) (Some (key, value)) (Some value)
        }
        ensures drops { (old : V) → result ≡ Ok (Some old) → K-Drop.dropped key }
        ensures refused {
            (entry : _) → result ≡ Err entry
            → (entry ≡ (key, value)) × (self.new.entries ≡ self.old.entries) × KeepsValid self.old self.new
        }
        ensures absent {
            (entry : _) → result ≡ Err entry
            → (cmp : _) → Searches (λ stored. O-Order.gives (record { now = key }, stored)) cmp (cmp key)
            → IsValid cmp self.old → lookup (cmp key) self.old.entries ≡ None
        }
    {
        let (key, value, gap) = match self.put_in_leaf(key, value, order) {
            Ok(old) => return Ok(old),
            Err(refused) => refused,
        };
        let Some(gap) = gap else {
            return Err((key, value));
        };
        if !self.make_room(gap) {
            return Err((key, value));
        }
        match self.put_in_leaf(key, value, order) {
            Ok(old) => return Ok(old),
            Err((key, value, _)) => return Err((key, value)),
        }
    }

    /// It splits no node. If the leaf is full, it also gives the gap where the key belongs.
    #[inline]
    fn put_in_leaf<O: Order<K>>(
        &mut self,
        key: K,
        value: V,
        order: O,
    ) -> Result<Option<V>, (K, V, Option<Position>)>
        ensures puts {
            (old : _) → result ≡ Ok old
            → (cmp : _) → Searches (λ stored. O-Order.gives (record { now = key }, stored)) cmp (cmp key)
            → IsValid cmp self.old
            → (old ≡ lookup (cmp key) self.old.entries)
              × Alters cmp self.old self.new (cmp key) (Some (key, value)) (Some value)
        }
        ensures drops { (old : V) → result ≡ Ok (Some old) → K-Drop.dropped key }
        ensures refused {
            (back : _) → result ≡ Err back → (back.0 ≡ key) × (back.1 ≡ value) × (self.new ≡ self.old)
        }
        ensures absent {
            (back : _) → result ≡ Err back
            → (cmp : _) → Searches (λ stored. O-Order.gives (record { now = key }, stored)) cmp (cmp key)
            → IsValid cmp self.old → lookup (cmp key) self.old.entries ≡ None
        }
    {
        let (row, place, gap, _) = find_mut(
            &mut self.root,
            self.insertions,
            self.len,
            Key(&key, order),
        );
        let index = match place {
            Ok(index) => return Ok(Some(mem::replace(row.at_mut(index).1, value))),
            Err(index) => index,
        };

        let count = row.len();
        if count >= MOST {
            return Err((key, value, Some(gap)));
        }
        if self.len == !0 {
            return Err((key, value, None));
        }
        if let Err((key, value)) = row.try_insert(index, key, value) {
            return Err((key, value, None));
        }
        self.insertions = self.insertions.after(index, count);
        self.len += 1;
        Ok(None)
    }

    /// Makes room in the gap's leaf, and returns whether there was memory for that.
    #[inline(never)]
    fn make_room(&mut self, mut gap: Position) -> bool
        ensures { (self.new.entries ≡ self.old.entries) × KeepsValid self.old self.new }
    {
        if self.root.is_blocked(gap) {
            let kept = cut_before(gap);
            if !self.root.try_grow(kept) {
                return false;
            }
            gap = after_split(0, kept, gap);
        }
        self.root.try_spread(gap)
    }
}

impl<K, V> Node<K, V> {
    /// Whether it is full, and so is each node from here to the gap.
    fn is_blocked(&self, gap: Position) -> bool
        ensures { result ≡ true → 63 ≤ self.now.entry_count }
    {
        if self.entries.len() < MOST {
            return false;
        }
        let (mut node, (mut digit, mut rest)) = (self, gap.split());
        while digit < node.children.len() {
            node = vec::at(&node.children, digit);
            if node.entries.len() < MOST {
                return false;
            }
            (digit, rest) = rest.split();
        }
        true
    }
}

impl<K: Drop, V: Drop> Node<K, V> {
    /// Splits each node below that is blocked.
    fn try_spread(&mut self, gap: Position) -> bool
        requires { IsFirm (shape_of self.old) }
        ensures keeps { self.new.all ≡ self.old.all }
        ensures shape { Spreads (shape_of self.old) (shape_of self.new) }
    {
        let Some(gap) = self.try_unblock(gap) else {
            return false;
        };
        let (index, rest) = gap.split();
        if index >= self.children.len() {
            return true;
        }
        vec::at_mut(&mut self.children, index).try_spread(rest)
    }

    /// Splits the gap's child if that is blocked, and returns where the gap is then.
    fn try_unblock(&mut self, gap: Position) -> Option<Position>
        requires { IsEven (shape_of self.old) }
        ensures keeps { self.new.all ≡ self.old.all }
        ensures shape { Spreads (shape_of self.old) (shape_of self.new) }
    {
        let (index, rest) = gap.split();
        if index >= self.children.len() || self.entries.len() >= MOST {
            return Some(gap);
        }
        if !vec::at(&self.children, index).is_blocked(rest) {
            return Some(gap);
        }
        let kept = cut_before(rest);
        if !self.try_split_child(index, kept) {
            return None;
        }
        Some(after_split(index, kept, rest))
    }

    /// Splits a full root, under a new one.
    fn try_grow(&mut self, kept: usize) -> bool
        requires full { IsTree (shape_of self.old) × 63 ≤ self.old.entry_count }
        requires cut { CanCut 62 kept }
        ensures keeps { self.new.all ≡ self.old.all }
        ensures shape { IsTree (shape_of self.new) }
    {
        if self.first_leaf().1.is_longest() {
            return false;
        }
        let entries = mem::replace(&mut self.entries, Row::new());
        let children = mem::replace(&mut self.children, Vec::new());
        if let Err(lower) = self.children.try_push(Node { entries, children }) {
            *self = lower;
            return false;
        }
        if self.try_split_child(0, kept) {
            return true;
        }
        self.shrink();
        false
    }

    /// Splits a full child. An empty node holds the new child's place until nothing more can be refused.
    fn try_split_child(&mut self, index: usize, kept: usize) -> bool
        requires inside { IsInner (shape_of self.old) × index ≤ self.old.entry_count }
        requires full { IsFilled index (shape_of self.old) × CanCut 62 kept }
        ensures keeps { self.new.all ≡ self.old.all }
        ensures inner { IsInner (shape_of self.new) }
        ensures splits { result ≡ true → SplitsChild index 62 kept (shape_of self.old) (shape_of self.new) }
        ensures stays { result ≡ false → self.new ≡ self.old }
    {
        if self.children.try_push(Node::new()).is_err() {
            return false;
        }
        let child = vec::at_mut(&mut self.children, index);
        let Some(upper) = child.try_split(kept, &mut self.entries, index) else {
            self.children.pop();
            return false;
        };
        insert_for_last(&mut self.children, index + 1, upper);
        true
    }

    /// Keeps the first `kept` entries, moves the next to the parent's index, and returns a node of the others.
    fn try_split(&mut self, kept: usize, parent: &mut Row<K, V>, index: usize) -> Option<Node<K, V>>
        requires { (self.old.entry_count ≡ 63) × CanCut 62 kept × index ≤ length parent.old }
        ensures { Divides self kept parent index result }
    {
        let start = kept + 1;
        let mut children = try_blanks(self.children.len().saturating_sub(start))?;
        let entries = self
            .entries
            .try_split(kept, room_after(kept) as u16, parent, index)?;
        exchange_tail(&mut self.children, start, &mut children);
        Some(Node { entries, children })
    }
}

/// How many entries a full node keeps, given the gap that needs room. The reasons are `cut_for`'s.
fn cut_before(gap: Position) -> usize
    ensures { CanCut 62 result }
{
    match gap.split().0 {
        0 => LEAST + SLACK,
        MOST => MOST - LEAST - SLACK,
        _ => HALF,
    }
}

/// So many empty nodes, with room for a node's children.
fn try_blanks<K: Drop, V: Drop>(count: usize) -> Option<Vec<Node<K, V>>>
    ensures { (all : _) → result ≡ Some all → length all ≡ count }
{
    let mut all = Vec::new();
    if count > 0 {
        all.try_reserve_exact(MOST + 2).ok()?;
    }
    while all.len() < count {
        all.try_push(Node::new()).ok()?;
    }
    Some(all)
}

/// Moves what follows the first `kept` elements over as many others.
fn exchange_tail<T: Drop>(all: &mut Vec<T>, kept: usize, rest: &mut Vec<T>)
    requires { length rest.old ≡ length all.old - kept }
    ensures front { all.new ≡ take kept all.old }
    ensures rest { rest.new ≡ drop kept all.old }
{
    if all.len() <= kept {
        return;
    }
    let tail = all.as_mut_slice().split_at_mut(kept).1;
    tail.swap_with_slice(rest.as_mut_slice());
    all.truncate(kept);
}

/// Inserts a value, and drops the last element to make room.
fn insert_for_last<T: Drop>(all: &mut Vec<T>, index: usize, value: T)
    requires { index < length all.old }
    ensures {
        (front : List T) (last : T) → all.old ≡ front ++ [ last ] → all.new ≡ take index front ++ value ∷ drop index front
    }
{
    let tail = all.as_mut_slice().split_at_mut(index).1;
    tail.rotate_right(1);
    tail[0] = value;
}
