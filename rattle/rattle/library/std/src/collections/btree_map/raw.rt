// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A balanced tree, whatever order its keys are in. Both `BTreeMap` and the dialect's map wrap one.

ghost { from Rattle.std.specs.Collections.Nodes.Balance use IsShort, IsTree };
ghost { from Rattle.std.specs.Collections.Nodes use shape_of };

use super::node::{LEAST, Node};
use super::search::{NO_TREND, Trend};
use super::{IntoEntries, Position};
use crate::alloc::out_of_memory;
use crate::collections::focus::Held;
use crate::collections::ord_key::{ByOrd, Key, Query};
use crate::collections::{OrdKey, OrdQuery};
use core::marker::Model;
use core::mem::{self, needs_drop};

pub(crate) struct RawMap<K, V> {
    pub(super) root: Node<K, V>,
    pub(super) len: usize,
    pub(super) insertions: Trend,
    pub(super) removals: Trend,

    pub(super) ghost is_tree: { IsTree (shape_of root) },
    pub(super) ghost counts: { len ≡ length root.all },
}

impl<K, V> Model for RawMap<K, V> {
    ghost Value = { specs.raw_tree.RawMap K V };
    ghost RawMap = {
        λ root len _ _. record { entries = root.all; len = len; rank = root.rank; shape = shape_of root }
    };
}

unsafe impl<#[may_dangle] K: Drop, #[may_dangle] V: Drop> Drop for RawMap<K, V> {
    ghost dropped = { λ it. specs.dropping.AllEntries it.entries K-Drop.dropped V-Drop.dropped };

    #[inline]
    fn drop(&mut self)
        total_if {
            specs.dropping.AllEntries self.entries (K-Drop.drop-total_if this-call) (V-Drop.drop-total_if this-call)
        }
        panics_only_if {
            specs.dropping.AnyPanics self.entries (K-Drop.drop-allows this-call) (V-Drop.drop-allows this-call)
        }
        spec defaults {
            record {
                ends = λ bounds _ it _. ((bounds.0).0 it.0, (bounds.1.0).0 it.1);
                panics = λ (_, it, _, cause). elim cause [
                    | inl key ↦ inl (inl (it.0, key))
                    | inr value ↦ inr (inl (inl (it.1, value)))
                ];
            }
        }
    {
        // A smaller map is one leaf, which drops in order by itself.
        if self.len > 2 * LEAST && (needs_drop::<K>() || needs_drop::<V>()) {
            self.root.clear();
            self.len = 0;
        }
    }
}

impl<K, V> RawMap<K, V> {
    pub(crate) const fn new() -> RawMap<K, V>
        ensures valid { (cmp : _) → specs.raw_tree.IsValid cmp result }
        ensures empty { result.entries ≡ [] }
        ensures len { result.len ≡ 0 }
    {
        RawMap {
            root: Node::new(),
            len: 0,
            insertions: NO_TREND,
            removals: NO_TREND,
        }
    }

    pub(crate) fn destroy_empty(self)
        requires { length self.entries ≡ 0 }
    {
        let Node { entries, children } = self.into_root();
        entries.destroy_empty();
        children.destroy_empty();
    }

    pub(crate) fn len(&self) -> usize
        ensures entries {
            (cmp : _) → specs.raw_tree.IsValid cmp self.now → result ≡ length self.now.entries
        }
        ensures len { result ≡ self.now.len }
        ensures none { result ≡ 0 → self.now.entries ≡ [] }
        ensures fits { length self.now.entries < 2 ^ 63 }
    {
        self.len
    }

    pub(crate) fn is_empty(&self) -> bool
        ensures { result ≡ eqb self.now.len 0 }
    {
        self.len == 0
    }

    pub(crate) fn clear(&mut self)
    where
        K: Drop,
        V: Drop,
        ensures { (self.new.entries ≡ []) × (self.new.len ≡ 0) }
        ensures drops { specs.dropping.AllEntries self.old.entries K-Drop.dropped V-Drop.dropped }
    {
        *self = RawMap::new();
    }

    #[inline]
    pub(crate) fn into_entries(self) -> IntoEntries<K, V>
        ensures all { (result.left ≡ self.entries) × (result.len ≡ self.len) }
        ensures fits { result.len < 2 ^ 64 }
    {
        let len = self.len();
        IntoEntries::new(self.into_root(), len)
    }

    #[inline]
    pub(super) fn into_root(mut self) -> Node<K, V>
        ensures { (result.all ≡ self.entries) × IsTree (shape_of result) }
    {
        let root = mem::replace(&mut self.root, Node::new());
        self.len = 0;
        unsafe { mem::forget_linear(self) };
        root
    }
}

impl<K: Ord, V> RawMap<K, V> {
    #[inline]
    pub(crate) fn get<Q: OrdQuery>(&self, key: Q) -> Option<&V>
    where
        K: OrdKey<Q>,
        ensures {
            specs.raw_tree.IsValid K-Ord.cmp self.now
            → specs.btree.seen result
                ≡ specs.btree.lookup (specs.against Q-Ord.cmp K-Borrow.borrowed key) self.now.entries
        }
    {
        Some(self.get_key_value(key)?.1)
    }

    #[inline]
    pub(crate) fn get_mut<Q: OrdQuery>(&mut self, key: Q) -> Option<&mut V>
    where
        K: OrdKey<Q>,
        ensures {
            specs.raw_tree.IsValid K-Ord.cmp self.old
            → specs.raw_tree.Lends K-Ord.cmp self.old self.new (specs.against Q-Ord.cmp K-Borrow.borrowed key) result
        }
    {
        self.get_mut_by(Query(key))
    }

    #[inline]
    pub(super) fn hold(&mut self, key: &K, position: &mut Position) -> Option<Held<'_, K, V>>
        ensures {
            specs.raw_tree.IsValid K-Ord.cmp self.old
            → specs.raw_tree.IsValid K-Ord.cmp self.new
              × specs.raw_tree.Locates (K-Ord.cmp key.now) self.old self.new position.new.field-0 result
        }
    {
        self.hold_by(Key(key, ByOrd), position)
    }
}

impl<K: Ord + Drop, V: Drop> RawMap<K, V> {
    /// If the key is present, this keeps the stored key and returns the old value.
    pub(crate) fn insert(&mut self, key: K, value: V) -> Option<V>
        ensures {
            specs.raw_tree.IsValid K-Ord.cmp self.old
            → (result ≡ specs.btree.lookup (K-Ord.cmp key) self.old.entries)
              × specs.raw_tree.Alters K-Ord.cmp self.old self.new (K-Ord.cmp key) (Some (key, value)) (Some value)
        }
        ensures drops { (old : V) → result ≡ Some old → K-Drop.dropped key }
    {
        self.insert_by(key, value, ByOrd)
    }

    pub(super) fn try_put(&mut self, key: K, value: V) -> Result<Option<V>, (K, V)>
        ensures puts {
            (old : _) → result ≡ Ok old → specs.raw_tree.IsValid K-Ord.cmp self.old
            → (old ≡ specs.btree.lookup (K-Ord.cmp key) self.old.entries)
              × specs.raw_tree.Alters K-Ord.cmp self.old self.new (K-Ord.cmp key) (Some (key, value)) (Some value)
        }
        ensures drops { (old : V) → result ≡ Ok (Some old) → K-Drop.dropped key }
        ensures refused {
            (entry : _) → result ≡ Err entry
            → (entry ≡ (key, value)) × (self.new.entries ≡ self.old.entries)
              × specs.raw_tree.KeepsValid self.old self.new
        }
        ensures absent {
            (entry : _) → result ≡ Err entry → specs.raw_tree.IsValid K-Ord.cmp self.old
            → specs.btree.lookup (K-Ord.cmp key) self.old.entries ≡ None
        }
    {
        self.try_put_by(key, value, ByOrd)
    }

    pub(crate) fn remove<Q: OrdQuery>(&mut self, key: Q) -> Option<V>
    where
        K: OrdKey<Q>,
        ensures {
            specs.raw_tree.IsValid K-Ord.cmp self.old
            → (result ≡ specs.btree.lookup (specs.against Q-Ord.cmp K-Borrow.borrowed key) self.old.entries)
              × specs.raw_tree.Alters K-Ord.cmp self.old self.new (specs.against Q-Ord.cmp K-Borrow.borrowed key)
                  None None
        }
        ensures drops {
            specs.raw_tree.IsValid K-Ord.cmp self.old → (stored : K)
            → specs.btree.lookup_key (specs.against Q-Ord.cmp K-Borrow.borrowed key) self.old.entries ≡ Some stored
            → K-Drop.dropped stored
        }
    {
        let (_, value) = self.remove_entry(key)?;
        Some(value)
    }
}

/// Follows the removal of an entry from the root's tree.
#[inline]
pub(super) fn lose_one<K: Drop, V: Drop>(root: &mut Node<K, V>, len: &mut usize)
    requires { IsShort (shape_of root.old) }
    ensures keeps { root.new.all ≡ root.old.all }
    ensures shape { IsTree (shape_of root.new) }
    ensures len { len.new ≡ len.old - 1 }
{
    root.shrink();
    *len = one_fewer(*len);
}

#[inline]
pub(super) fn one_more(len: usize) -> usize
    ensures { result ≡ len + 1 }
{
    if len == !0 {
        out_of_memory();
    }
    len + 1
}

#[inline]
pub(super) fn one_fewer(len: usize) -> usize
    ensures { result ≡ len - 1 }
{
    if len == 0 { 0 } else { len - 1 }
}
