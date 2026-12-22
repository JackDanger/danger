// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A walk's least item is its first, and its greatest is its last.
//!
//! These hide `LooseIterator`'s methods, which compare every item. Plain Rattle keeps `Iterator`'s, since its caller
//! may name another order than the map's.

use crate::collections::{btree_map, btree_set};
use core::lang::rust::LooseOrd;

macro_rules! ascends {
    ([$($generics:tt)*] $Walk:ty, $Item:ty) => {
        impl<$($generics)*> $Walk {
            #[partial]
            #[inline]
            pub fn min(mut self) -> Option<$Item>
            where
                $Item: LooseOrd,
            {
                self.next()
            }

            #[partial]
            #[inline]
            pub fn max(mut self) -> Option<$Item>
            where
                $Item: LooseOrd,
            {
                self.next_back()
            }
        }
    };
}

ascends!(['a, K, V] btree_map::Iter<'a, K, V>, (&'a K, &'a V));
ascends!(['a, K, V] btree_map::IterMut<'a, K, V>, (&'a K, &'a mut V));
ascends!(['a, K, V] btree_map::Keys<'a, K, V>, &'a K);
ascends!(['a, K, V] btree_map::Range<'a, K, V>, (&'a K, &'a V));
ascends!(['a, K, V] btree_map::RangeMut<'a, K, V>, (&'a K, &'a mut V));
ascends!([K: Drop, V: Drop] btree_map::IntoIter<K, V>, (K, V));
ascends!([K: Drop, V: Drop] btree_map::IntoKeys<K, V>, K);
ascends!(['a, K] btree_set::Iter<'a, K>, &'a K);
ascends!(['a, K] btree_set::Range<'a, K>, &'a K);
ascends!([K: Drop] btree_set::IntoIter<K>, K);
