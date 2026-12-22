// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The methods of a `HashSet` that are about its capacity, or that give a stored key back.

use crate::collections::{HashKey, HashQuery};
use super::HashSet;
use crate::collections::hash_map::lawful::LawfulMap;
use core::hash::{BuildHasher, FoldState, Hash};
use core::marker::Model;

impl<K: Hash, S: BuildHasher> HashSet<K, S> {
    pub fn capacity(&self) -> usize
        ensures { specs.hashed.size self.now ≤ result }
    {
        self.map.capacity()
    }

    pub fn take<Q: HashQuery>(&mut self, key: Q) -> Option<K>
    where
        K: HashKey<Q>,
        S: BuildHasher,
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            let test = specs.against Q-PartialEq.eq K-Borrow.borrowed key in
            specs.hash.IsFunction hashes
            → (result ≡ specs.hashed.lookup_key self.old test)
              × specs.hashed.Deletes K-PartialEq.eq hashes test self.old self.new
        }
    {
        Some(self.map.remove_entry(key)?.0)
    }

    /// Removes each key that passes the test, as the iterator reaches it.
    pub fn extract_if<F: FnMut(&K) -> bool + Unconditional>(
        &mut self,
        test: F,
    ) -> ExtractIf<'_, K, F, S>
        ensures { result ≡ specs.visiting.extracting self test }
    {
        ExtractIf {
            map: &mut self.map.0,
            slot: 0,
            test,
        }
    }
}

impl<K: Hash + Eq + Drop, S: BuildHasher> HashSet<K, S> {
    /// Stores this key, and returns the equal one that was there.
    pub fn replace(&mut self, key: K) -> Option<K>
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → (result ≡ specs.hashed.lookup_key self.old (K-PartialEq.eq key))
              × specs.hashed.Renews K-PartialEq.eq hashes key self.old self.new
        }
    {
        self.map.0.replace_key(key)
    }

    pub fn shrink_to_fit(&mut self)
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes → specs.hashed.IsSameMap K-PartialEq.eq hashes self.old self.new
        }
    {
        self.shrink_to(0);
    }

    pub fn shrink_to(&mut self, capacity: usize)
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes → specs.hashed.IsSameMap K-PartialEq.eq hashes self.old self.new
        }
    {
        self.map.shrink_to(capacity);
    }
}

#[keyed_by(Eq, Hash, BuildHasher)]
pub struct ExtractIf<'a, K: Hash, F, S: BuildHasher = FoldState> {
    map: &'a mut LawfulMap<K, (), S>,
    slot: usize,
    test: F,
}

impl<'a, K: Hash, F, S: BuildHasher> Model for ExtractIf<'a, K, F, S> {
    ghost Value = { specs.visiting.Extracting K (Unit {0}) F };
    ghost ExtractIf = { λ map slot test. specs.raw.extracting map slot test };
}

unsafe impl<
    #[may_dangle] 'a,
    level m,
    #[may_dangle] K: Hash,
    #[may_dangle] F: Drop<m>,
    #[may_dangle] S: BuildHasher,
> Drop<m> for ExtractIf<'a, K, F, S> {
    ghost dropped = { λ it. Lift {0, m} (it.new ≡ it.now.map) × F-Drop.dropped it.now.test };

    fn drop(&mut self);
}

impl<K: Hash, F: FnMut(&K) -> bool + Unconditional, S: BuildHasher> Iterator for ExtractIf<
    '_,
    K,
    F,
    S,
> {
    type Item = K;

    ghost next_gives = { specs.visiting.ExtractsKey F-FnMut.post };
    ghost remaining = { specs.distinct.untested_keys F-FnMut.post };

    fn next(&mut self) -> Option<K> {
        self.map.raw.extract_key(&mut self.slot, &mut self.test)
    }
}
