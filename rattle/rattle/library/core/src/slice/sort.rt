// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sorting. Each sort takes O(n log n) comparisons, and O(n) if the items already rise or strictly fall.
//! Whatever the comparisons answer, it ends and keeps every item.
//!
//! The stable sorts need a buffer, so their methods are in `std`. The items here are public for it.

mod heap;
mod insertion;
mod merge;
mod network;
mod order;
mod pivot;
mod stable;
mod unstable;

pub use heap::{greater_child, sift_down, sort_heap};
pub use order::{By, ByKey, ByLooseOrd, ByOrd, Order};
pub use stable::{sort_stably, spare_len};
pub(crate) use unstable::{select_nth, unstable_sort};

use super::MutSlice;
use crate::cell::Seen;
use crate::cmp::Ordering;
use crate::marker::PhantomData;

/// What is before an element, the element, and what is after it.
type Parts<'a, T> = (&'a mut [T], &'a mut T, &'a mut [T]);

impl<'a, T> MutSlice<'a, T> {
    pub fn sort_unstable(self)
    where
        T: Ord,
        ensures permutes { specs.sort.Permutes self }
        ensures moves { specs.sort.Moves self }
        ensures sorts { specs.cmp.IsSorted T-Ord.cmp self.new }
    {
        unstable_sort(self, ByOrd);
    }

    pub fn sort_unstable_by<F>(self, compare: F)
    where
        F: FnMut(&T, &T) -> Ordering + Drop,
        requires {
            (state : F) (x y : T) (_ : specs.calls.Reaches F-FnMut.post compare state)
            (_ : specs.sort.IsAmong self.old x) (_ : specs.sort.IsAmong self.old y)
            → F-FnMut.pre state (record { now = x }, record { now = y })
        }
        ensures permutes { specs.sort.Permutes self }
        ensures moves { specs.sort.Moves self }
        ensures sorts {
            (cmp : T → T → specs.cmp.Ordering)
            → specs.sort.GoesBy F-FnMut.post compare cmp
            → specs.cmp.IsSorted cmp self.new
        }
    {
        let items = Seen::of(&self);
        unstable_sort(self, By(compare, items));
    }

    pub fn sort_unstable_by_key<K, F>(self, key_of: F)
    where
        K: Ord + Drop,
        F: FnMut(&T) -> K + Drop,
        requires {
            (state : F) (x : T) (_ : specs.calls.Reaches F-FnMut.post key_of state) (_ : specs.sort.IsAmong self.old x)
            → F-FnMut.pre state (record { now = x })
        }
        ensures permutes { specs.sort.Permutes self }
        ensures moves { specs.sort.Moves self }
        ensures sorts {
            (part : T → K)
            → specs.search.Computes F-FnMut.post key_of part
            → specs.cmp.IsSorted (λ x y. K-Ord.cmp (part x) (part y)) self.new
        }
    {
        let items = Seen::of(&self);
        unstable_sort(self, ByKey(key_of, items, PhantomData));
    }

    /// Puts at `index` what a sort would, with nothing greater before it and nothing less after it.
    /// It panics unless there is such an element.
    #[track_caller]
    pub fn select_nth_unstable(self, index: usize) -> Parts<'a, T>
    where
        T: Ord,
        ensures splits { specs.sort.SplitsAt self index result }
        ensures moves { specs.sort.MovesInto self result }
        ensures selects { specs.sort.Selects T-Ord.cmp result }
        panics_only_if { length self.old ≤ index ⊎ bounds-panic }
    {
        select_nth(self, index, ByOrd)
    }

    #[track_caller]
    pub fn select_nth_unstable_by<F>(self, index: usize, compare: F) -> Parts<'a, T>
    where
        F: FnMut(&T, &T) -> Ordering + Drop,
        requires {
            (state : F) (x y : T) (_ : specs.calls.Reaches F-FnMut.post compare state)
            (_ : specs.sort.IsAmong self.old x) (_ : specs.sort.IsAmong self.old y)
            → F-FnMut.pre state (record { now = x }, record { now = y })
        }
        ensures splits { specs.sort.SplitsAt self index result }
        ensures moves { specs.sort.MovesInto self result }
        ensures selects {
            (cmp : T → T → specs.cmp.Ordering)
            → specs.sort.GoesBy F-FnMut.post compare cmp
            → specs.sort.Selects cmp result
        }
        panics_only_if { length self.old ≤ index ⊎ bounds-panic }
    {
        let items = Seen::of(&self);
        select_nth(self, index, By(compare, items))
    }

    #[track_caller]
    pub fn select_nth_unstable_by_key<K, F>(self, index: usize, key_of: F) -> Parts<'a, T>
    where
        K: Ord + Drop,
        F: FnMut(&T) -> K + Drop,
        requires {
            (state : F) (x : T) (_ : specs.calls.Reaches F-FnMut.post key_of state) (_ : specs.sort.IsAmong self.old x)
            → F-FnMut.pre state (record { now = x })
        }
        ensures splits { specs.sort.SplitsAt self index result }
        ensures moves { specs.sort.MovesInto self result }
        ensures selects {
            (part : T → K)
            → specs.search.Computes F-FnMut.post key_of part
            → specs.sort.Selects (λ x y. K-Ord.cmp (part x) (part y)) result
        }
        panics_only_if { length self.old ≤ index ⊎ bounds-panic }
    {
        let items = Seen::of(&self);
        select_nth(self, index, ByKey(key_of, items, PhantomData))
    }
}
