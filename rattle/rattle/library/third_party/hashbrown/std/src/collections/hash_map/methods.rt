// Modified by Anthropic, 2026-12-14

//! The methods of a `RawMap` that are about its capacity, or that reach a stored key.

use crate::collections::{HashKey, HashQuery};
use super::RawMap;
use super::loose::{Entry, OccupiedEntry, VacantEntry};
use core::hash::{BuildHasher, hash_with};

impl<K, V> RawMap<K, V> {
    pub fn capacity(&self) -> usize
        ensures { specs.raw.size self.now ≤ result }
    {
        self.table.capacity()
    }

    pub fn get_key_value<Q: HashQuery, S: BuildHasher>(&self, key: Q, hasher: &S) -> Option<(&K, &V)>
    where
        K: HashKey<Q>,
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            let test = specs.against Q-PartialEq.eq K-Borrow.borrowed key in
            specs.raw.IsValid K-PartialEq.eq hashes self.now
            → (elim result [ Some it ↦ Some it.0.now | None ↦ None ]
                ≡ specs.hashed.lookup_key (specs.raw.entries self.now) test)
              × (elim result [ Some it ↦ Some it.1.now | None ↦ None ]
                  ≡ specs.hashed.lookup (specs.raw.entries self.now) test)
        }
    {
        let (key, value) = self.used(self.find::<_, S>(hash_with(hasher, &key), key)?);
        Some((key, value))
    }

    pub fn extract_if<F: FnMut(&K, &mut V) -> bool + Unconditional>(&mut self, test: F) -> ExtractIf<'_, K, V, F> {
        ExtractIf { map: self, slot: 0, test }
    }
}

#[derive(Drop)]
pub struct ExtractIf<'a, K, V, F> {
    map: &'a mut RawMap<K, V>,
    slot: usize,
    test: F,
}

impl<K, V, F: FnMut(&K, &mut V) -> bool + Unconditional> Iterator for ExtractIf<'_, K, V, F> {
    type Item = (K, V);

    #[partial]
    #[never_panics]
    fn next(&mut self) -> Option<(K, V)> {
        self.map.extract(&mut self.slot, &mut self.test)
    }
}

impl<'a, K, V> Entry<'a, K, V> {
    pub fn key(&self) -> &K {
        match self {
            Entry::Occupied(entry) => entry.key(),
            Entry::Vacant(entry) => entry.key(),
        }
    }

    pub fn or_insert_with_key<F: FnOnce(&K) -> V + Unconditional + Drop>(self, make: F) -> &'a mut V {
        match self {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => {
                let value = make(entry.key());
                entry.insert(value)
            }
        }
    }

    pub fn insert_entry(self, value: V) -> OccupiedEntry<'a, K, V>
    where
        V: Drop,
    {
        match self {
            Entry::Occupied(mut entry) => {
                entry.insert(value);
                entry
            }
            Entry::Vacant(entry) => entry.insert_entry(value),
        }
    }
}

impl<'a, K, V> VacantEntry<'a, K, V> {
    pub fn into_key(self) -> K {
        self.key
    }

    #[inline]
    pub fn insert_entry(self, value: V) -> OccupiedEntry<'a, K, V>
        ensures puts { specs.raw.Puts self.2 (self.1, value) result.1 self.0.old result.0.old }
        ensures goes_on { result.0.new ≡ self.0.new }
    {
        let VacantEntry { map, key, hash } = self;
        let slot = map.put(hash, (key, value));
        OccupiedEntry { map, slot }
    }
}
