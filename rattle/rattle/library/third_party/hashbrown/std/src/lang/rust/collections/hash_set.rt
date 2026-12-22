// Modified by Anthropic, 2026-12-14

use super::LooseEquivalent;
use crate::alloc::AllocError;
use crate::collections::hash_map::likely_new;
use crate::collections::hash_map::RawMap;
use crate::collections::hash_map::loose::{Entry, LooseMap};
use crate::collections::hash_set::{self as lawful, Drain, IntoIter, Iter};
use crate::fmt::{self, Debug, Formatter};
use core::hash::{BuildHasher, FoldState, Hash};
use core::lang::rust::{LooseEq, LooseHash, LoosePartialEq, hash_with};

#[derive(Clone, Drop)]
#[keyed_by(LooseEq, LooseHash)]
pub struct HashSet<K, S = FoldState>(LooseMap<K, (), S>);

impl<K> HashSet<K> {
    pub fn new() -> Self
        ensures { specs.raw.size result.field-0.raw ≡ 0 }
    {
        HashSet::with_hasher(FoldState)
    }

    #[partial]
    pub fn with_capacity(capacity: usize) -> Self
        ensures { specs.raw.size result.field-0.raw ≡ 0 }
    {
        HashSet::with_capacity_and_hasher(capacity, FoldState)
    }
}

impl<K, S> HashSet<K, S> {
    pub const fn with_hasher(hasher: S) -> Self
        ensures { specs.raw.size result.field-0.raw ≡ 0 }
    {
        HashSet(LooseMap::with_hasher(hasher))
    }

    #[partial]
    pub fn with_capacity_and_hasher(capacity: usize, hasher: S) -> Self
        ensures { specs.raw.size result.field-0.raw ≡ 0 }
    {
        HashSet(LooseMap::with_capacity_and_hasher(capacity, hasher))
    }

    pub fn hasher(&self) -> &S {
        self.0.hasher()
    }

    pub fn len(&self) -> usize
        ensures { result ≡ specs.raw.size self.now.field-0.raw }
    {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool
        ensures { result ≡ eqb (specs.raw.size self.now.field-0.raw) 0 }
    {
        self.0.is_empty()
    }

    pub fn capacity(&self) -> usize {
        self.0.capacity()
    }

    pub fn iter(&self) -> Iter<'_, K> {
        self.0.keys()
    }

    #[partial]
    pub fn drain(&mut self) -> Drain<'_, K> {
        self.0.drain_firsts()
    }

    pub fn extract_if<F: FnMut(&K) -> bool + Unconditional>(
        &mut self,
        test: F,
    ) -> ExtractIf<'_, K, F> {
        ExtractIf {
            map: &mut self.0.raw,
            slot: 0,
            test,
        }
    }

    #[partial]
    pub fn contains<Q: LooseEquivalent<K>>(&self, key: Q) -> bool
    where
        S: BuildHasher,
    {
        self.get(key).is_some()
    }

    #[partial]
    #[inline]
    pub fn get<Q: LooseEquivalent<K>>(&self, key: Q) -> Option<&K>
    where
        S: BuildHasher,
    {
        let hasher = &self.0.hasher;
        Some(
            self.0
                .raw
                .get_by(
                    hash_with(hasher, &key),
                    move |own: &K| LooseEquivalent::equivalent(&key, own),
                )?
                .0,
        )
    }

    #[partial]
    pub fn take<Q: LooseEquivalent<K>>(&mut self, key: Q) -> Option<K>
    where
        S: BuildHasher,
    {
        let hasher = &self.0.hasher;
        Some(
            self.0
                .raw
                .remove_by(
                    hash_with(hasher, &key),
                    move |own: &K| LooseEquivalent::equivalent(&key, own),
                )?
                .0,
        )
    }
}

impl<K: Drop, S> HashSet<K, S> {
    pub fn clear(&mut self) {
        self.0.clear();
    }

    #[partial]
    pub fn retain<F: FnMut(&K) -> bool + Unconditional + Drop>(&mut self, mut keep: F) {
        self.0.retain(|key: &K, _: &mut ()| keep(key));
    }

    #[partial]
    pub fn remove<Q: LooseEquivalent<K>>(&mut self, key: Q) -> bool
    where
        S: BuildHasher,
    {
        self.take(key).is_some()
    }
}

impl<K: LooseHash + LooseEq, S: BuildHasher> HashSet<K, S> {
    #[partial]
    pub fn is_subset(&self, other: &HashSet<K, S>) -> bool {
        self.len() <= other.len() && self.difference(other).next().is_none()
    }

    #[partial]
    pub fn is_superset(&self, other: &HashSet<K, S>) -> bool {
        other.is_subset(self)
    }

    #[partial]
    pub fn is_disjoint(&self, other: &HashSet<K, S>) -> bool {
        self.intersection(other).next().is_none()
    }
}

impl<K: LooseHash + LooseEq + Drop, S: BuildHasher> HashSet<K, S> {
    #[partial]
    pub fn reserve(&mut self, additional: usize) {
        let hasher = &self.0.hasher;
        self.0
            .raw
            .reserve_by(additional, |key: &K| hash_with(hasher, key));
    }

    #[partial]
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocError> {
        let hasher = &self.0.hasher;
        self.0
            .raw
            .try_reserve_by(additional, |key: &K| hash_with(hasher, key))
    }

    #[partial]
    pub fn insert(&mut self, key: K) -> bool {
        let hasher = &self.0.hasher;
        match self.0.raw.entry_by(
            key,
            |key: &K, own: &K| LoosePartialEq::eq(key, own),
            |key: &K| hash_with(hasher, key),
        ) {
            Entry::Occupied(_entry) => false,
            Entry::Vacant(entry) => {
                entry.insert(());
                true
            }
        }
    }

    #[partial]
    pub fn replace(&mut self, key: K) -> Option<K> {
        let hasher = &self.0.hasher;
        let is_equal = |key: &K, own: &K| LoosePartialEq::eq(key, own);
        Some(
            self.0
                .raw
                .replace_by(key, (), is_equal, |key: &K| hash_with(hasher, key))?
                .0,
        )
    }

    #[partial]
    pub fn shrink_to_fit(&mut self) {
        self.shrink_to(0);
    }

    #[partial]
    pub fn shrink_to(&mut self, capacity: usize) {
        let hasher = &self.0.hasher;
        self.0
            .raw
            .shrink_by(capacity, |key: &K| hash_with(hasher, key));
    }
}

impl<K: Hash + Eq, S: BuildHasher> HashSet<K, S> {
    pub fn from_native(lawful: lawful::HashSet<K, S>) -> Self {
        let lawful::HashSet { map } = lawful;
        HashSet(map.into_loose())
    }

    /// Nothing is known of this table, so it inserts each key again.
    #[partial]
    pub fn into_native(self) -> lawful::HashSet<K, S>
    where
        K: Drop,
    {
        let HashSet(LooseMap { raw, hasher }) = self;
        let mut native = lawful::HashSet::with_capacity_and_hasher(raw.len(), hasher);
        for (key, _) in raw {
            native.insert(key);
        }
        native
    }
}

impl<K, S: Default> Default for HashSet<K, S> {
    ghost is_default = { λ it. specs.raw.size it.field-0.raw ≡ 0 };

    fn default() -> Self {
        HashSet::with_hasher(S::default())
    }
}

impl<K: Debug, S> Debug for HashSet<K, S> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

impl<K: LooseHash + LooseEq + Drop, const N: usize> From<[K; N]> for HashSet<K> {
    #[partial]
    fn from(items: [K; N]) -> Self {
        items.into_iter().collect()
    }
}

impl<K: LooseHash + LooseEq + Drop, S: BuildHasher> Extend<K> for HashSet<K, S> {
    #[partial]
    fn extend<I>(&mut self, items: I)
    where
        I: IntoIterator<Item = K> + Drop,
        I::IntoIter: Drop,
    {
        let items = items.into_iter();
        self.reserve(likely_new(items.size_hint().0, self.is_empty()));
        for item in items {
            self.insert(item);
        }
    }
}

impl<K: LooseHash + LooseEq + Drop, S: BuildHasher + Default> FromIterator<K> for HashSet<K, S> {
    #[partial]
    fn from_iter<I>(items: I) -> HashSet<K, S>
    where
        I: IntoIterator<Item = K> + Drop,
        I::IntoIter: Drop,
    {
        let mut collected = Self::with_hasher(S::default());
        collected.extend(items);
        collected
    }
}

impl<K, S: Drop> IntoIterator for HashSet<K, S> {
    type Item = K;
    type IntoIter = IntoIter<K>;

    fn into_iter(self) -> IntoIter<K> {
        let HashSet(map) = self;
        map.into_firsts()
    }
}

impl<'a, K, S> IntoIterator for &'a HashSet<K, S> {
    type Item = &'a K;
    type IntoIter = Iter<'a, K>;

    fn into_iter(self) -> Iter<'a, K> {
        self.iter()
    }
}

impl<'a, K: LooseHash + LooseEq + Copy + 'a, S: BuildHasher> Extend<&'a K> for HashSet<K, S> {
    #[partial]
    fn extend<I>(&mut self, items: I)
    where
        I: IntoIterator<Item = &'a K> + Drop,
        I::IntoIter: Drop,
    {
        let items = items.into_iter();
        self.reserve(likely_new(items.size_hint().0, self.is_empty()));
        for item in items {
            self.insert(*item);
        }
    }
}

impl<K: LooseHash + LooseEq, S: BuildHasher> LoosePartialEq for HashSet<K, S> {
    #[partial]
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.is_subset(other)
    }
}

impl<K: LooseHash + LooseEq, S: BuildHasher> LooseEq for HashSet<K, S> {}

#[derive(Drop)]
pub struct ExtractIf<'a, K, F> {
    map: &'a mut RawMap<K, ()>,
    slot: usize,
    test: F,
}

impl<K, F: FnMut(&K) -> bool + Unconditional> Iterator for ExtractIf<'_, K, F> {
    type Item = K;

    #[partial]
    fn next(&mut self) -> Option<K> {
        self.map.extract_key(&mut self.slot, &mut self.test)
    }
}
