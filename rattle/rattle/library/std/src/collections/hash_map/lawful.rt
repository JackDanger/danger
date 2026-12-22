// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `RawMap` that is right for its keys' equality and hash. An entry borrows this, since it names a slot.

use super::RawMap;
use core::hash::{BuildHasher, Hash, hash_with};
use core::marker::Model;

#[keyed_by(Eq, Hash, BuildHasher)]
pub(crate) struct LawfulMap<K: Hash, V, S: BuildHasher> {
    pub(crate) raw: RawMap<K, V>,
    pub(super) hasher: S,

    pub(crate) ghost is_valid: {
        specs.raw.IsKept K-PartialEq.eq (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) raw
    },
}

impl<K: Hash, V, S: BuildHasher> Model for LawfulMap<K, V, S> {
    ghost Value = { specs.raw.Raw K V };
    ghost LawfulMap = { λ raw _. raw };
}

unsafe impl<#[may_dangle] K: Drop, #[may_dangle] V: Drop, #[may_dangle] S: Drop> Drop for LawfulMap<
    K,
    V,
    S,
>
where
    K: Hash,
    S: BuildHasher,
{
    ghost dropped = { λ it. specs.dropping.AllEntries (specs.raw.entries it) K-Drop.dropped V-Drop.dropped };

    #[inline]
    fn drop(&mut self)
        total_if {
            specs.dropping.AllEntries (specs.raw.entries self)
                (K-Drop.drop-total_if this-call) (V-Drop.drop-total_if this-call)
            × ((hasher : S) → S-Drop.drop-total_if this-call hasher)
        }
        panics_only_if {
            specs.dropping.AnyPanics (specs.raw.entries self)
                (K-Drop.drop-allows this-call) (V-Drop.drop-allows this-call)
            ⊎ ((hasher : S) × S-Drop.drop-allows this-call hasher panic)
        }
        spec defaults {
            record {
                ends = λ bounds. (λ _ it _. ((bounds.0).0 it.0, (bounds.1.0).0 it.1), (bounds.1.1.0).0);
                panics = elim [
                    | inl (_, it, _, inl key) ↦ inl (inl (it.0, key))
                    | inl (_, it, _, inr value) ↦ inr (inl (inl (it.1, value)))
                    | inr hasher ↦ inr (inr (inl (inl hasher)))
                ];
            }
        };
}

impl<K: Hash, V, S: BuildHasher> LawfulMap<K, V, S> {
    #[inline]
    pub(super) fn take(&mut self, slot: usize) -> (K, V)
        requires { specs.raw.IsUsed self.old slot }
        ensures takes { specs.raw.Takes slot result self.old self.new }
        ensures was_valid {
            specs.raw.IsKept K-PartialEq.eq (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) self.old
        }
    {
        self.raw.take(slot)
    }

    /// For one new key.
    #[inline]
    pub(super) fn make_room(&mut self, hash: u64, key: &K)
        requires {
            specs.raw.IsNew K-PartialEq.eq (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) self.old key.now hash
        }
        ensures room { 0 < specs.raw.room self.new }
        ensures is_new {
            specs.raw.IsNew K-PartialEq.eq (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) self.new key.now hash
        }
        ensures same {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → specs.hashed.IsSameMap K-PartialEq.eq hashes (specs.raw.entries self.old) (specs.raw.entries self.new)
        }
    {
        self.raw.make_room(1, &self.hasher);
    }

    #[inline]
    pub(super) fn put(&mut self, hash: u64, entry: (K, V)) -> usize
        requires room { 0 < specs.raw.room self.old }
        requires is_new {
            specs.raw.IsNew K-PartialEq.eq (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) self.old entry.0 hash
        }
        ensures is_used { specs.raw.IsUsed self.new result }
        ensures is_at { specs.raw.HasEntry self.new result entry }
        ensures inserts {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → specs.hashed.Inserts K-PartialEq.eq hashes entry (specs.raw.entries self.old) (specs.raw.entries self.new)
        }
    {
        self.raw.put(hash, entry)
    }

    #[inline]
    pub(super) fn value_at(&mut self, slot: usize) -> &mut V
        requires { specs.raw.IsUsed self.old slot }
        ensures writes { (key : K) × specs.raw.Writes slot (key, result.old) (key, result.new) self.old self.new }
        ensures was_valid {
            specs.raw.IsKept K-PartialEq.eq (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) self.old
        }
    {
        self.raw.at_mut(slot).1
    }
}

impl<K: Hash, S: BuildHasher> LawfulMap<K, (), S> {
    /// Stores this key, and returns the equal one that was there.
    pub(crate) fn replace_key(&mut self, key: K) -> Option<K>
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → (result ≡ specs.hashed.lookup_key (specs.raw.entries self.old) (K-PartialEq.eq key))
              × specs.hashed.Renews K-PartialEq.eq hashes key (specs.raw.entries self.old) (specs.raw.entries self.new)
        }
    {
        let hash = hash_with(&self.hasher, &key);
        if let Some(slot) = self.raw.find::<_, S>(hash, &key) {
            return Some(self.raw.exchange(slot, (key, ())).0);
        }
        self.make_room(hash, &key);
        self.put(hash, (key, ()));
        None
    }
}
