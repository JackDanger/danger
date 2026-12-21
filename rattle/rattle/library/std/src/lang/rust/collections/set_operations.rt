// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Unions, intersections and differences.

use super::queries::ByLooseOrd;
use super::{BTreeSet, HashSet};
use crate::collections::btree_map::RawMap;
use crate::collections::btree_set::Merge;
use crate::collections::hash_set;
use crate::collections::set_operations::Kept;
use crate::fmt::{self, Debug, Formatter};
use crate::vec::Vec;
use core::cmp::Ordering;
use core::hash::{BuildHasher, FoldState};
use core::lang::rust::{LooseEq, LooseHash, LooseOrd};
use core::ops::{BitAnd, BitOr, BitXor, Sub};

macro_rules! operation {
    ($method:ident, $kept:expr) => {
        impl<K: LooseOrd> BTreeSet<K> {
            #[inline(never)]
            pub fn $method<'a>(&'a self, other: &'a BTreeSet<K>) -> Merged<'a, K> {
                Merged { merge: Merge::new(self.raw(), other.raw(), $kept) }
            }
        }

        impl<K: LooseHash + LooseEq, S: BuildHasher> HashSet<K, S> {
            pub fn $method<'a>(&'a self, other: &'a HashSet<K, S>) -> Selected<'a, K, S> {
                Selected::new(self, other, $kept)
            }
        }
    };
}

operation!(union, Kept { left: true, both: true, right: true });
operation!(intersection, Kept { left: false, both: true, right: false });
operation!(difference, Kept { left: true, both: false, right: false });
operation!(symmetric_difference, Kept { left: true, both: false, right: true });

/// Some keys of two `BTreeSet`s, in order.
#[derive_where(Clone, Drop)]
pub struct Merged<'a, K> {
    merge: Merge<'a, K>,
}

impl<'a, K> Merged<'a, K> {
    /// It hides `Iterator`'s, which compares every key.
    #[partial]
    pub fn min(mut self) -> Option<&'a K>
    where
        K: LooseOrd,
    {
        self.next()
    }

    /// Its keys are in order already, so it doesn't sort them.
    #[partial]
    fn take_set(&mut self) -> BTreeSet<K>
    where
        K: LooseOrd + Clone + Drop,
    {
        let room = self.merge.first_room().max(self.merge.size_hint().0);
        let mut entries = Vec::new();
        while let Some(key) = self.next() {
            if entries.is_empty() {
                entries = Vec::with_capacity(room);
            }
            entries.push((K::clone(key), ()));
        }
        if entries.is_empty() {
            return BTreeSet::new();
        }
        BTreeSet::from_raw(RawMap::from_rising(entries, ByLooseOrd))
    }
}

impl<'a, K: LooseOrd> Iterator for Merged<'a, K> {
    type Item = &'a K;

    #[partial]
    #[inline(always)]
    fn next(&mut self) -> Option<&'a K> {
        self.merge
            .next(&|one: &K, other: &K| LooseOrd::cmp(one, other))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.merge.size_hint()
    }
}

impl<K: LooseOrd + Debug> Debug for Merged<'_, K> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.clone()).finish()
    }
}

/// Some keys of one `HashSet`, and then some of another.
#[derive_where(Clone, Drop)]
pub struct Selected<'a, K, S = FoldState> {
    left: &'a HashSet<K, S>,
    right: &'a HashSet<K, S>,
    left_keys: hash_set::Iter<'a, K>,
    right_keys: hash_set::Iter<'a, K>,
    kept: Kept,
}

impl<'a, K, S> Selected<'a, K, S> {
    /// A union or an intersection looks up only the smaller set's keys.
    fn new(left: &'a HashSet<K, S>, right: &'a HashSet<K, S>, kept: Kept) -> Selected<'a, K, S> {
        let swaps = kept.both && if kept.left { left.len() < right.len() } else { left.len() > right.len() };
        let (left, right) = if swaps { (right, left) } else { (left, right) };
        Selected { left, right, left_keys: left.iter(), right_keys: right.iter(), kept }
    }

    #[partial]
    fn into_set(self) -> HashSet<K, S>
    where
        K: LooseHash + LooseEq + Clone + Drop,
        S: BuildHasher + Default,
    {
        let mut set = HashSet::with_hasher(S::default());
        for key in self {
            set.insert(K::clone(key));
        }
        set
    }
}

impl<'a, K: LooseHash + LooseEq, S: BuildHasher> Iterator for Selected<'a, K, S> {
    type Item = &'a K;

    #[partial]
    fn next(&mut self) -> Option<&'a K> {
        while let Some(key) = self.left_keys.next() {
            if self.kept.left == self.kept.both || self.right.contains(key) == self.kept.both {
                return Some(key);
            }
        }
        while self.kept.right && let Some(key) = self.right_keys.next() {
            if !self.left.contains(key) {
                return Some(key);
            }
        }
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.kept.selected_hint(self.left_keys.size_hint().0, self.right_keys.size_hint().0)
    }
}

impl<K: LooseHash + LooseEq + Debug, S: BuildHasher> Debug for Selected<'_, K, S> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.clone()).finish()
    }
}

// ---- Operators, which build a new set

impl<'b, K: LooseOrd + Clone + Drop> BitOr<&'b BTreeSet<K>> for &BTreeSet<K> {
    type Output = BTreeSet<K>;

    #[partial]
    fn bitor(self, other: &'b BTreeSet<K>) -> BTreeSet<K> {
        self.union(other).take_set()
    }
}

impl<'b, K: LooseHash + LooseEq + Clone + Drop, S: BuildHasher + Default> BitOr<&'b HashSet<K, S>>
    for &HashSet<K, S>
{
    type Output = HashSet<K, S>;

    #[partial]
    fn bitor(self, other: &'b HashSet<K, S>) -> HashSet<K, S> {
        self.union(other).into_set()
    }
}

impl<'b, K: LooseOrd + Clone + Drop> BitAnd<&'b BTreeSet<K>> for &BTreeSet<K> {
    type Output = BTreeSet<K>;

    #[partial]
    fn bitand(self, other: &'b BTreeSet<K>) -> BTreeSet<K> {
        self.intersection(other).take_set()
    }
}

impl<'b, K: LooseHash + LooseEq + Clone + Drop, S: BuildHasher + Default> BitAnd<&'b HashSet<K, S>>
    for &HashSet<K, S>
{
    type Output = HashSet<K, S>;

    #[partial]
    fn bitand(self, other: &'b HashSet<K, S>) -> HashSet<K, S> {
        self.intersection(other).into_set()
    }
}

impl<'b, K: LooseOrd + Clone + Drop> Sub<&'b BTreeSet<K>> for &BTreeSet<K> {
    type Output = BTreeSet<K>;

    #[partial]
    fn sub(self, other: &'b BTreeSet<K>) -> BTreeSet<K> {
        self.difference(other).take_set()
    }
}

impl<'b, K: LooseHash + LooseEq + Clone + Drop, S: BuildHasher + Default> Sub<&'b HashSet<K, S>>
    for &HashSet<K, S>
{
    type Output = HashSet<K, S>;

    #[partial]
    fn sub(self, other: &'b HashSet<K, S>) -> HashSet<K, S> {
        self.difference(other).into_set()
    }
}

impl<'b, K: LooseOrd + Clone + Drop> BitXor<&'b BTreeSet<K>> for &BTreeSet<K> {
    type Output = BTreeSet<K>;

    #[partial]
    fn bitxor(self, other: &'b BTreeSet<K>) -> BTreeSet<K> {
        self.symmetric_difference(other).take_set()
    }
}

impl<'b, K: LooseHash + LooseEq + Clone + Drop, S: BuildHasher + Default> BitXor<&'b HashSet<K, S>>
    for &HashSet<K, S>
{
    type Output = HashSet<K, S>;

    #[partial]
    fn bitxor(self, other: &'b HashSet<K, S>) -> HashSet<K, S> {
        self.symmetric_difference(other).into_set()
    }
}
