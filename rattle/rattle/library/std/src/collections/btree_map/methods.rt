// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The methods of a `RawMap` that reach a stored key, or a range of entries.

use crate::collections::ord_key::{Query, against};
use crate::collections::{OrdKey, OrdQuery};
use super::leaves::{FIRST, LAST};
use super::{Position, RawMap};
use core::marker::Model;

/// Where an entry is. The first and the last can be reached with no position.
#[derive(Clone, Copy)]
pub(super) enum Place {
    End(bool),
    At(Position),
}

impl Model for Place {
    ghost Value = { specs.raw_tree.Place };
    ghost End = { specs.raw_tree.at_end };
    ghost At = { λ position. specs.raw_tree.at_position position.field-0 };
}

impl<K, V> RawMap<K, V> {
    #[inline]
    pub(super) fn remove_from(&mut self, place: Place) -> (K, V)
    where
        K: Drop,
        V: Drop,
        ensures valid { specs.raw_tree.KeepsValid self.old self.new }
        ensures takes {
            specs.raw_tree.IsPlace self.old place
            → specs.entries.TakesAt self.old.entries self.new.entries (specs.raw_tree.index_of self.old place) result
        }
        panics_only_if { specs.raw_tree.IsNowhere self.old place ⊎ bounds-panic }
    {
        match place {
            Place::At(position) => return self.remove_at(position),
            Place::End(FIRST) => return self.pop_first().unwrap(),
            Place::End(LAST) => return self.pop_last().unwrap(),
        }
    }
}

impl<K: Ord, V> RawMap<K, V> {
    #[inline]
    pub(crate) fn get_key_value<Q: OrdQuery>(&self, key: Q) -> Option<(&K, &V)>
    where
        K: OrdKey<Q>,
        ensures key {
            specs.raw_tree.IsValid K-Ord.cmp self.now
            → elim result [ Some it ↦ Some it.0.now | None ↦ None ]
              ≡ specs.btree.lookup_key (specs.against Q-Ord.cmp K-Borrow.borrowed key) self.now.entries
        }
        ensures value {
            specs.raw_tree.IsValid K-Ord.cmp self.now
            → elim result [ Some it ↦ Some it.1.now | None ↦ None ]
              ≡ specs.btree.lookup (specs.against Q-Ord.cmp K-Borrow.borrowed key) self.now.entries
        }
    {
        self.get_by(Query(key))
    }
}

impl<K: Ord + Drop, V: Drop> RawMap<K, V> {
    pub(crate) fn remove_entry<Q: OrdQuery>(&mut self, key: Q) -> Option<(K, V)>
    where
        K: OrdKey<Q>,
        ensures key {
            specs.raw_tree.IsValid K-Ord.cmp self.old
            → specs.nodes.key_of result
              ≡ specs.btree.lookup_key (specs.against Q-Ord.cmp K-Borrow.borrowed key) self.old.entries
        }
        ensures removes {
            let query = specs.against Q-Ord.cmp K-Borrow.borrowed key in
            specs.raw_tree.IsValid K-Ord.cmp self.old
            → specs.raw_tree.Alters K-Ord.cmp self.old self.new query None None
              × (specs.nodes.value_of result ≡ specs.btree.lookup query self.old.entries)
        }
    {
        self.remove_by(Query(key))
    }

    /// Keeps the entries that are below the key, and returns the others.
    #[partial]
    #[never_panics]
    pub(crate) fn split_off<Q: OrdQuery>(&mut self, key: Q) -> RawMap<K, V>
    where
        K: OrdKey<Q>,
        ensures kept { specs.raw_tree.KeepsValid self.old self.new }
        ensures moved { specs.raw_tree.KeepsValid self.old result }
        ensures parts {
            let query = specs.against Q-Ord.cmp K-Borrow.borrowed key in
            specs.raw_tree.IsValid K-Ord.cmp self.old
            → (self.new.entries ≡ specs.key_ranges.below query self.old.entries)
              × (result.entries ≡ specs.key_ranges.not_below query self.old.entries)
        }
    {
        let gap = self.boundary_by(key, false, &|key: Q, stored: &K| against(key, stored));
        self.split_off_at(gap)
    }
}
