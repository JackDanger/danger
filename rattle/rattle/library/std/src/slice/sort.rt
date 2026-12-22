// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The stable sorts. They are `core`'s, with a buffer from the heap.

use super::cached_keys::sort_by_keys;
use crate::slot::Slots;
use core::cell::Seen;
use core::cmp::Ordering;
use core::marker::PhantomData;
use core::slice::sort::{By, ByKey, ByOrd, Order, sort_stably, spare_len};

/// Only `core` can give a slice methods of its own, so this is in the prelude.
pub trait Sort<'a> {
    type Item: 'a;

    ghost items: { Self → specs.sort.MutValue (List Self-Item) };

    fn into_items(self) -> &'a mut [Self::Item]
        ensures { result ≡ items self };

    final fn sort(self)
    where
        Self::Item: Ord,
        ensures permutes { specs.sort.Permutes (Self-Sort.items self) }
        ensures moves { specs.sort.Moves (Self-Sort.items self) }
        ensures sorts { specs.sort.Sorts Self-Item-Ord.cmp (Self-Sort.items self) }
    {
        sort_with_buffer(self.into_items(), ByOrd);
    }

    final fn sort_by<F>(self, compare: F)
    where
        F: FnMut(&Self::Item, &Self::Item) -> Ordering + Drop,
        requires {
            (state : F) (x y : Self-Item) (_ : specs.calls.Reaches F-FnMut.post compare state)
            (_ : specs.sort.IsAmong (Self-Sort.items self).old x) (_ : specs.sort.IsAmong (Self-Sort.items self).old y)
            → F-FnMut.pre state (record { now = x }, record { now = y })
        }
        ensures permutes { specs.sort.Permutes (Self-Sort.items self) }
        ensures moves { specs.sort.Moves (Self-Sort.items self) }
        ensures sorts {
            (cmp : Self-Item → Self-Item → specs.cmp.Ordering)
            → specs.sort.GoesBy F-FnMut.post compare cmp
            → specs.sort.Sorts cmp (Self-Sort.items self)
        }
    {
        let items = self.into_items();
        let seen = Seen::of(&items);
        sort_with_buffer(items, By(compare, seen));
    }

    final fn sort_by_key<K, F>(self, key_of: F)
    where
        K: Ord + Drop,
        F: FnMut(&Self::Item) -> K + Drop,
        requires {
            (state : F) (x : Self-Item) (_ : specs.calls.Reaches F-FnMut.post key_of state)
            (_ : specs.sort.IsAmong (Self-Sort.items self).old x)
            → F-FnMut.pre state (record { now = x })
        }
        ensures permutes { specs.sort.Permutes (Self-Sort.items self) }
        ensures moves { specs.sort.Moves (Self-Sort.items self) }
        ensures sorts {
            (part : Self-Item → K)
            → specs.search.Computes F-FnMut.post key_of part
            → specs.sort.Sorts (λ x y. K-Ord.cmp (part x) (part y)) (Self-Sort.items self)
        }
    {
        let items = self.into_items();
        let seen = Seen::of(&items);
        sort_with_buffer(items, ByKey(key_of, seen, PhantomData));
    }

    /// It makes each item's key once.
    final fn sort_by_cached_key<K, F>(self, key_of: F)
    where
        K: Ord + Drop,
        F: FnMut(&Self::Item) -> K + Drop,
        requires {
            (state : F) (x : Self-Item) (_ : specs.calls.Reaches F-FnMut.post key_of state)
            (_ : specs.sort.IsAmong (Self-Sort.items self).old x)
            → F-FnMut.pre state (record { now = x })
        }
        ensures permutes { specs.sort.Permutes (Self-Sort.items self) }
        ensures moves { specs.sort.Moves (Self-Sort.items self) }
    {
        sort_by_keys(
            self.into_items(),
            key_of,
            |left: &K, right: &K| K::cmp(left, right),
        );
    }
}

impl<'a, T> Sort<'a> for &'a mut [T] {
    type Item = T;

    ghost items = { λ it. it };

    fn into_items(self) -> &'a mut [T] {
        self
    }
}

pub(crate) fn sort_with_buffer<T, O: Order<T> + Drop>(items: &mut [T], order: O)
    requires serves { specs.sorting.Serves O-Order.serving order items.old }
    ensures permutes { specs.sort.Permutes items }
    ensures moves { specs.sort.Moves items }
    ensures sorts {
        (cmp : T → T → specs.cmp.Ordering)
        → specs.cmp.IsTotalOrder cmp × O-Order.goes_by order cmp
        → specs.sort.Sorts cmp items
    }
{
    let mut spare = Slots::with_capacity(spare_len::<T>(items.len()));
    sort_stably(items, spare.as_mut_slice(), order);
}
