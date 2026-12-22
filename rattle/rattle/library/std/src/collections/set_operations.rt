// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Unions, intersections and differences.

use crate::collections::btree_set::Merge;
use crate::collections::{BTreeMap, BTreeSet, HashSet, hash_set};
use crate::fmt::{self, Debug, Formatter};
use crate::vec::Vec;
use core::hash::{BuildHasher, FoldState, Hash};
use core::iter::FusedIterator;
use core::marker::Model;

/// Which keys an operation keeps, by the sets that have them.
#[derive(Clone, Copy)]
pub(crate) struct Kept {
    pub(crate) left: bool,
    pub(crate) both: bool,
    pub(crate) right: bool,
}

impl Kept {
    /// How many keys a merge keeps, of so many on each side.
    pub(crate) fn merged_hint(self, left: usize, right: usize) -> (usize, Option<usize>) {
        match (self.left, self.both, self.right) {
            (false, _, _) => (0, Some(left.min(right))),
            (true, _, false) => (left.saturating_sub(right), Some(left)),
            (true, true, true) => (left.max(right), left.checked_add(right)),
            (true, false, true) => (0, left.checked_add(right)),
        }
    }

    /// The same, when each key is looked up in the other set.
    pub(crate) fn selected_hint(self, left: usize, right: usize) -> (usize, Option<usize>) {
        let least = if self.left && self.both { left } else { 0 };
        (least, if self.right { left.checked_add(right) } else { Some(left) })
    }
}

macro_rules! operation {
    ($method:ident, $rule:path, $kept:expr) => {
        impl<K: Ord> BTreeSet<K> {
            #[inline(never)]
            pub fn $method<'a>(&'a self, other: &'a BTreeSet<K>) -> Merged<'a, K>
                ensures picks {
                    specs.ordered_sets.Picks K-Ord.cmp ( $rule ) self.now other.now
                        (specs.ordered_sets.picked K-Ord.cmp result)
                }
                ensures fits { specs.ordered_sets.untested result < 2 ^ 65 }
            {
                Merged::new(self, other, $kept)
            }
        }

        impl<K: Hash + Eq, S: BuildHasher> HashSet<K, S> {
            pub fn $method<'a>(&'a self, other: &'a HashSet<K, S>) -> Selected<'a, K, S>
                ensures picks {
                    specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
                    → specs.set_operations.Picks K-PartialEq.eq ( $rule ) self.now other.now
                        (specs.set_operations.selected K-PartialEq.eq result)
                }
                ensures fits { specs.set_operations.untested result < 2 ^ 65 }
            {
                Selected::new(self, other, $kept)
            }
        }
    };
}

operation!(
    union,
    specs::Collections::SetOperations::union,
    Kept { left: true, both: true, right: true }
);
operation!(
    intersection,
    specs::Collections::SetOperations::intersection,
    Kept { left: false, both: true, right: false }
);
operation!(
    difference,
    specs::Collections::SetOperations::difference,
    Kept { left: true, both: false, right: false }
);
operation!(
    symmetric_difference,
    specs::Collections::SetOperations::symmetric_difference,
    Kept { left: true, both: false, right: true }
);

/// Some keys of two `BTreeSet`s, in order.
#[derive_where(Clone, Drop)]
#[keyed_by(Ord)]
pub struct Merged<'a, K: Ord> {
    merge: Merge<'a, K>,

    ghost sorted: { specs.sides.AreSorted K-Ord.cmp merge },
}

impl<'a, K: Ord> Model for Merged<'a, K> {
    ghost Value = { specs.ordered_sets.Merging K };
    ghost Merged = { λ merge. specs.sides.merging_of merge };
}

impl<'a, K: Ord> Merged<'a, K> {
    #[inline(always)]
    fn new(left: &'a BTreeSet<K>, right: &'a BTreeSet<K>, kept: Kept) -> Merged<'a, K>
        requires with_right { kept.left ≡ false → kept.right ≡ false }
        requires without_right { kept.right ≡ false → kept.both ≡ not kept.left }
        ensures picks {
            specs.ordered_sets.Picks K-Ord.cmp (specs.set_operations.rule kept.left kept.both kept.right)
                left.now right.now (specs.ordered_sets.picked K-Ord.cmp result)
        }
        ensures fits { specs.ordered_sets.untested result < 2 ^ 65 }
    {
        Merged {
            merge: Merge::new(&left.map.sorted.raw, &right.map.sorted.raw, kept),
        }
    }

    #[partial]
    #[never_panics]
    pub(super) fn into_set(self) -> BTreeSet<K>
    where
        K: Ord + Clone + Drop,
        ensures {
            specs.clone.IsEquality K-Clone.is_clone
            → (key : K)
            → specs.btree.has (K-Ord.cmp key) result
              ≡ specs.ordered_sets.is_among K-Ord.cmp key (specs.ordered_sets.picked K-Ord.cmp self)
        }
    {
        let mut entries = Vec::new();
        for key in self {
            entries.push((K::clone(key), ()));
        }
        BTreeSet { map: BTreeMap::from_entries(entries) }
    }
}

impl<'a, K: Ord> Iterator for Merged<'a, K> {
    type Item = &'a K;

    ghost next_gives = { specs.iter.Lifted (specs.ordered_sets.Merges K-Ord.cmp) };
    ghost remaining = { specs.ordered_sets.merging K-Ord.cmp };

    #[partial]
    #[never_panics]
    #[inline(always)]
    fn next(&mut self) -> Option<&'a K>
        total_if { specs.ordered_sets.untested self.old < specs.set_operations.endless × bounds-end }
    {
        self.merge.next(&|one: &K, other: &K| K::cmp(one, other))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.merge.size_hint()
    }
}

impl<'a, K: Ord> FusedIterator for Merged<'a, K> {}

impl<K: Ord + Debug> Debug for Merged<'_, K> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.clone()).finish()
    }
}

/// Some keys of one `HashSet`, and then some of another.
#[derive_where(Clone, Drop)]
#[keyed_by(Eq, Hash, BuildHasher)]
pub struct Selected<'a, K: Hash, S: BuildHasher = FoldState> {
    left: &'a HashSet<K, S>,
    right: &'a HashSet<K, S>,
    left_keys: hash_set::Iter<'a, K>,
    right_keys: hash_set::Iter<'a, K>,
    kept: Kept,
}

impl<'a, K: Hash, S: BuildHasher> Model for Selected<'a, K, S> {
    ghost Value = { specs.set_operations.Selecting K };
    ghost Selected = {
        λ left right left_keys right_keys kept. record {
          left = left.now;
          right = right.now;
          left_keys = left_keys;
          right_keys = right_keys;
          rule = specs.set_operations.rule kept.left kept.both kept.right
        }
    };
}

impl<'a, K: Hash, S: BuildHasher> Selected<'a, K, S> {
    /// A union or an intersection looks up only the smaller set's keys.
    fn new(left: &'a HashSet<K, S>, right: &'a HashSet<K, S>, kept: Kept) -> Selected<'a, K, S>
        requires { kept.both ≡ true → kept.left ≡ kept.right }
        ensures picks {
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → specs.set_operations.Picks K-PartialEq.eq (specs.set_operations.rule kept.left kept.both kept.right)
                left.now right.now (specs.set_operations.selected K-PartialEq.eq result)
        }
        ensures fits { specs.set_operations.untested result < 2 ^ 65 }
    {
        let (left_len, right_len) = (left.len(), right.len());
        let swaps = kept.both && if kept.left { left_len < right_len } else { left_len > right_len };
        let (left, right) = if swaps { (right, left) } else { (left, right) };
        Selected { left, right, left_keys: left.iter(), right_keys: right.iter(), kept }
    }

    pub(super) fn into_set(self) -> HashSet<K, S>
    where
        K: Clone + Drop,
        S: Default,
        requires { specs.set_operations.untested self < 2 ^ 65 }
        ensures {
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → specs.clone.IsEquality K-Clone.is_clone
            → (key : K)
            → specs.hashed.has result (K-PartialEq.eq key)
              ≡ specs.set_operations.any (K-PartialEq.eq key) (specs.set_operations.selected K-PartialEq.eq self)
        }
    {
        let mut set = HashSet::with_hasher(S::default());
        for key in self {
            set.insert(K::clone(key));
        }
        set
    }
}

impl<'a, K: Hash + Eq, S: BuildHasher> Iterator for Selected<'a, K, S> {
    type Item = &'a K;

    ghost next_gives = {
        specs.iter.Lifted (specs.set_operations.Selects K-PartialEq.eq
            (specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)))
    };
    ghost remaining = {
        specs.set_operations.selecting K-PartialEq.eq
            (specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash))
    };

    #[partial]
    #[never_panics]
    fn next(&mut self) -> Option<&'a K>
        total_if { specs.set_operations.untested self.old < specs.set_operations.endless × bounds-end }
    {
        let Selected { left, right, left_keys, right_keys, kept } = self;
        while let Some(key) = left_keys.next() {
            if if kept.left == kept.both { kept.both } else { right.contains(key) == kept.both } {
                return Some(key);
            }
        }
        while kept.right && let Some(key) = right_keys.next() {
            if !left.contains(key) {
                return Some(key);
            }
        }
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.kept.selected_hint(self.left_keys.size_hint().0, self.right_keys.size_hint().0)
    }
}

impl<'a, K: Hash + Eq, S: BuildHasher> FusedIterator for Selected<'a, K, S> {}

impl<K: Hash + Eq + Debug, S: BuildHasher> Debug for Selected<'_, K, S> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.clone()).finish()
    }
}
