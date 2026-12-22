// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Going straight down to a leaf: the first, the last, or that of a gap. Most changes there touch no other node.

ghost { from Rattle.core.specs.Traits.Iterator use YieldsFirst, YieldsLast };
ghost { from Rattle.std.specs.Collections.Nodes.Balance use IsEven, IsTree };
ghost { from Rattle.std.specs.Collections.Nodes.Spots use LendsRow, beside };
ghost { from Rattle.std.specs.Collections.Nodes use inserted_at, shape_of };
ghost { from Rattle.std.specs.Collections.RawTree use IsGap, IsValid, KeepsValid };

use super::node::{LEAST, MOST, Node};
use super::raw::{lose_one, one_fewer, one_more};
use super::row::Row;
use super::{Position, RawMap};
use crate::collections::focus::Held;
use crate::vec;

pub(crate) const FIRST: bool = true;
pub(crate) const LAST: bool = false;

impl<K, V> RawMap<K, V> {
    #[inline]
    pub(crate) fn first_key_value(&self) -> Option<(&K, &V)>
        ensures {
            elim result [ Some it ↦ Some (it.0.now, it.1.now) | None ↦ None ]
            ≡ specs.btree.get_elem? self.now.entries 0
        }
    {
        let leaf = end_leaf(&self.root, FIRST);
        if leaf.is_empty() {
            return None;
        }
        Some(leaf.at(0))
    }

    #[inline]
    pub(crate) fn last_key_value(&self) -> Option<(&K, &V)>
        ensures {
            elim result [ Some it ↦ Some (it.0.now, it.1.now) | None ↦ None ]
            ≡ specs.btree.get_elem? self.now.entries (length self.now.entries - 1)
        }
    {
        let leaf = end_leaf(&self.root, LAST);
        if leaf.is_empty() {
            return None;
        }
        Some(leaf.at(leaf.len() - 1))
    }

    #[inline(always)]
    pub(super) fn hold_end(&mut self, is_first: bool) -> Option<Held<'_, K, V>>
        ensures valid { specs.raw_tree.KeepsValid self.old self.new }
        ensures lends { specs.raw_tree.HoldsEnd self.old self.new is_first result }
    {
        let leaf = end_leaf_mut(&mut self.root, is_first);
        if leaf.is_empty() {
            return None;
        }
        let index = if is_first { 0 } else { leaf.len() - 1 };
        Some(leaf.hold(index))
    }

    /// Its entries, if they are all in one leaf.
    #[inline]
    pub(crate) fn only_leaf(&self) -> Option<&Row<K, V>>
        ensures { (leaf : _) → result ≡ Some leaf → leaf.now ≡ self.now.entries }
    {
        if self.root.children.len() > 0 {
            return None;
        }
        Some(&self.root.entries)
    }

    /// As `insert_at`, but it lends the value.
    pub(super) fn insert_and_lend(&mut self, gap: Position, key: K, value: V) -> &mut V
        ensures value { result.old ≡ value }
        ensures inserts {
            self.new.entries ≡ inserted_at self.old.entries (self.old.rank gap.field-0) (key, result.new)
        }
        ensures valid {
            (cmp : _) → specs.cmp.IsTotalOrder cmp → IsValid cmp self.old → IsGap (cmp key) self.old gap.field-0
            → IsValid cmp self.new
        }
    {
        let (leaf, index) = leaf_at(&mut self.root, gap);
        if leaf.len() >= MOST {
            let position = self.insert_at(gap, (key, value));
            return unsafe { self.hold_at(position).unwrap_unchecked() }.1;
        }
        self.len = one_more(self.len);
        leaf.insert(index, key, value);
        leaf.at_mut(index).1
    }
}

impl<K: Drop, V: Drop> RawMap<K, V> {
    #[inline]
    pub(crate) fn pop_first(&mut self) -> Option<(K, V)>
        ensures valid { KeepsValid self.old self.new }
        ensures gives { YieldsFirst self.old.entries result self.new.entries }
    {
        if self.len == 0 {
            return None;
        }
        let least = self.root.least_in_leaf();
        let leaf = end_leaf_mut(&mut self.root, FIRST);
        if leaf.len() <= least {
            return self.pop_first_and_mend();
        }
        self.len = one_fewer(self.len);
        leaf.pop_first()
    }

    #[inline]
    pub(crate) fn pop_last(&mut self) -> Option<(K, V)>
        ensures valid { KeepsValid self.old self.new }
        ensures gives { YieldsLast self.old.entries result self.new.entries }
    {
        if self.len == 0 {
            return None;
        }
        let least = self.root.least_in_leaf();
        let leaf = end_leaf_mut(&mut self.root, LAST);
        if leaf.len() <= least {
            return self.pop_last_and_mend();
        }
        self.len = one_fewer(self.len);
        leaf.pop_last()
    }

    #[inline(never)]
    fn pop_first_and_mend(&mut self) -> Option<(K, V)>
        ensures valid { KeepsValid self.old self.new }
        ensures gives { YieldsFirst self.old.entries result self.new.entries }
    {
        let entry = self.root.pop_first()?;
        lose_one(&mut self.root, &mut self.len);
        Some(entry)
    }

    #[inline(never)]
    fn pop_last_and_mend(&mut self) -> Option<(K, V)>
        ensures valid { KeepsValid self.old self.new }
        ensures gives { YieldsLast self.old.entries result self.new.entries }
    {
        let entry = self.root.pop_last()?;
        lose_one(&mut self.root, &mut self.len);
        Some(entry)
    }
}

impl<K, V> Node<K, V> {
    /// The fewest entries that a leaf of this root's tree keeps.
    #[inline(always)]
    pub(super) fn least_in_leaf(&self) -> usize
        ensures { 0 < length self.now.below → 15 ≤ result }
    {
        if self.children.len() == 0 { 0 } else { LEAST }
    }
}

#[inline(always)]
fn end_leaf<K, V>(root: &Node<K, V>, is_first: bool) -> &Row<K, V>
    requires { IsEven (shape_of root.now) }
    ensures parts { (others : _) × (root.now.all ≡ beside is_first result.now others) }
    ensures empty { length result.now ≡ 0 → root.now.all ≡ [] }
{
    let mut node = root;
    while node.children.len() > 0 {
        let index = end_index(&node.entries, is_first);
        node = vec::at(&node.children, index);
    }
    &node.entries
}

#[inline(always)]
fn end_leaf_mut<K, V>(root: &mut Node<K, V>, is_first: bool) -> &mut Row<K, V>
    requires { IsTree (shape_of root.old) }
    ensures lends { LendsRow root result true }
    ensures parts {
        (others : _)
        × (root.old.all ≡ beside is_first result.old others) × (root.new.all ≡ beside is_first result.new others)
    }
    ensures empty { length result.old ≡ 0 → root.old.all ≡ [] }
{
    let mut node = root;
    while node.children.len() > 0 {
        let index = end_index(&node.entries, is_first);
        node = vec::at_mut(&mut node.children, index);
    }
    &mut node.entries
}

#[inline(always)]
pub(super) fn end_index<K, V>(entries: &Row<K, V>, is_first: bool) -> usize
    ensures { result ≡ cond is_first 0 (length entries.now) }
{
    if is_first { 0 } else { entries.len() }
}

/// The leaf that has the gap, and how many of its entries precede that.
#[inline(always)]
fn leaf_at<K, V>(root: &mut Node<K, V>, gap: Position) -> (&mut Row<K, V>, usize)
    requires { IsTree (shape_of root.old) }
    ensures inside { result.1 ≤ length result.0.old }
    ensures lends { LendsRow root result.0 true }
    ensures inserts {
        (added : K × V) → result.0.new ≡ take result.1 result.0.old ++ added ∷ drop result.1 result.0.old
        → root.new.all ≡ inserted_at root.old.all (root.old.rank gap.field-0) added
    }
{
    let mut node = root;
    let mut rest = gap;
    loop {
        let (digit, lower) = rest.split();
        let index = digit.min(node.entries.len());
        if node.children.len() == 0 {
            return (&mut node.entries, index);
        }
        node = vec::at_mut(&mut node.children, index);
        rest = lower;
    }
}
