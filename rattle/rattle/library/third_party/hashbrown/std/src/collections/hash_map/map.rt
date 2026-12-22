// Modified by Anthropic, 2026-12-14

//! The public map. A contract sees only its entries.

use crate::alloc::AllocError;
use crate::collections::hash_map::likely_new;
use crate::collections::{HashKey, HashQuery};
use super::{
    Entry, ExtractIf, IntoIter, IntoKeys, IntoValues, Iter, IterMut, Keys, OccupiedEntry, RawMap,
    VacantEntry, Values, ValuesMut,
};
use super::lawful::LawfulMap;
use super::loose::LooseMap;
use crate::collections::halves::{Firsts, Seconds};
use crate::fmt::{self, Debug, Formatter};
use core::clone::ExactClone;
use core::hash::{BuildHasher, FoldState, Hash, hash_with};
use core::marker::Model;
use core::ops::Index;

#[keyed_by(Eq, Hash, BuildHasher)]
pub struct HashMap<K: Hash, V, S: BuildHasher = FoldState>(pub(crate) LawfulMap<K, V, S>);

impl<K: Hash, V, S: BuildHasher> Model for HashMap<K, V, S> {
    ghost Value = { specs.hashed.Map K V };
    ghost HashMap = { λ map. specs.raw.entries map };
}

unsafe impl<#[may_dangle] K: Drop, #[may_dangle] V: Drop, #[may_dangle] S: Drop> Drop for HashMap<
    K,
    V,
    S,
>
where
    K: Hash,
    S: BuildHasher,
{
    ghost dropped = { λ it. specs.dropping.AllEntries (specs.hashed.entries it) K-Drop.dropped V-Drop.dropped };

    #[inline]
    fn drop(&mut self)
        total_if {
            specs.dropping.AllEntries (specs.hashed.entries self)
                (K-Drop.drop-total_if this-call) (V-Drop.drop-total_if this-call)
            × ((hasher : S) → S-Drop.drop-total_if this-call hasher)
        }
        panics_only_if {
            specs.dropping.AnyPanics (specs.hashed.entries self)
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

impl<K: Hash, V> HashMap<K, V> {
    pub fn new() -> Self
        ensures { specs.hashed.IsEmptyMap result }
    {
        HashMap::with_hasher(FoldState)
    }

    pub fn with_capacity(capacity: usize) -> Self
        ensures { specs.hashed.IsEmptyMap result }
    {
        HashMap::with_capacity_and_hasher(capacity, FoldState)
    }
}

impl<K: Hash, V, S: BuildHasher> HashMap<K, V, S> {
    pub const fn with_hasher(hasher: S) -> Self
        ensures { specs.hashed.IsEmptyMap result }
    {
        HashMap(LawfulMap {
            raw: RawMap::new(),
            hasher,
        })
    }

    pub fn with_capacity_and_hasher(capacity: usize, hasher: S) -> Self
        ensures { specs.hashed.IsEmptyMap result }
    {
        HashMap(LawfulMap {
            raw: RawMap::with_capacity(capacity),
            hasher,
        })
    }

    pub fn hasher(&self) -> &S {
        &self.0.hasher
    }

    pub fn capacity(&self) -> usize
        ensures { specs.hashed.size self.now ≤ result }
    {
        self.0.raw.capacity()
    }

    #[inline]
    pub fn len(&self) -> usize
        ensures size { result ≡ specs.hashed.size self.now }
        ensures entries {
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → specs.hashed.size self.now ≡ length (specs.hashed.entries self.now)
        }
        ensures is_map {
            specs.hashed.IsKept K-PartialEq.eq (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) self.now
        }
    {
        self.0.raw.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool
        ensures size { result ≡ eqb (specs.hashed.size self.now) 0 }
        ensures entries {
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → specs.hashed.size self.now ≡ length (specs.hashed.entries self.now)
        }
        ensures is_map {
            specs.hashed.IsKept K-PartialEq.eq (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) self.now
        }
    {
        self.0.raw.len() == 0
    }

    /// Frees an empty map, even if its keys and values can't be dropped.
    pub fn destroy_empty(self)
    where
        S: Drop,
        requires { specs.hashed.size self ≡ 0 }
    {
        let HashMap(LawfulMap { raw, hasher }) = self;
        raw.destroy_empty();
        drop(hasher);
    }

    #[inline]
    pub fn iter(&self) -> Iter<'_, K, V>
        ensures entries { result ≡ specs.hashed.entries self.now }
        ensures fits { length result < 2 ^ 64 }
    {
        self.0.raw.iter()
    }

    #[inline]
    pub fn iter_mut(&mut self) -> IterMut<'_, K, V>
        ensures lends { specs.iter.LendsAll self result }
        ensures keys { specs.counted.firsts self.new ≡ specs.counted.firsts self.old }
        ensures fits { result.len < 2 ^ 64 }
    {
        self.0.raw.iter_mut()
    }

    pub fn keys(&self) -> Keys<'_, K, V>
        ensures keys { result ≡ specs.counted.firsts (specs.hashed.entries self.now) }
        ensures fits { length result < 2 ^ 64 }
    {
        Keys(self.iter())
    }

    pub fn values(&self) -> Values<'_, K, V>
        ensures values { result ≡ specs.counted.seconds (specs.hashed.entries self.now) }
        ensures fits { length result < 2 ^ 64 }
    {
        Values(self.iter())
    }

    pub fn values_mut(&mut self) -> ValuesMut<'_, K, V>
        ensures lends { specs.iter.LendsAll (specs.visiting.values_in self) result }
        ensures keys { specs.counted.firsts self.new ≡ specs.counted.firsts self.old }
        ensures fits { result.len < 2 ^ 64 }
    {
        ValuesMut(self.iter_mut())
    }

    pub fn into_keys(self) -> IntoKeys<K, V>
    where
        K: Drop,
        S: Drop,
        ensures { result ≡ specs.hashed.entries self }
        ensures fits { length result < 2 ^ 64 }
    {
        Firsts(self.into_iter())
    }

    pub fn into_values(self) -> IntoValues<K, V>
    where
        K: Drop,
        S: Drop,
        ensures { result ≡ specs.hashed.entries self }
        ensures fits { length result < 2 ^ 64 }
    {
        Seconds(self.into_iter())
    }

    #[inline]
    pub fn clear(&mut self)
    where
        K: Drop,
        V: Drop,
        ensures { specs.hashed.IsEmptyMap self.new }
    {
        self.0.raw.clear();
    }

    #[inline]
    pub fn retain<F: FnMut(&K, &mut V) -> bool + Unconditional + Drop>(&mut self, mut keep: F)
    where
        K: Drop,
        V: Drop,
        ensures value {
            specs.visiting.InAnyOrder (specs.sifting.Retains F-FnMut.post keep) self.old self.new
        }
        ensures was_map {
            specs.hashed.IsKept K-PartialEq.eq (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) self.old
        }
        ensures is_map {
            specs.hashed.IsKept K-PartialEq.eq (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) self.new
        }
    {
        self.0.raw.retain(keep);
    }

    /// The map is empty at once, and gets a new table of the same capacity.
    #[inline]
    pub fn drain(&mut self) -> IntoIter<K, V>
    where
        K: Drop,
        ensures { (result ≡ specs.hashed.entries self.old) × specs.hashed.IsEmptyMap self.new }
        ensures fits { length result < 2 ^ 64 }
    {
        self.0.raw.drain()
    }

    /// Removes each entry that passes the test, as the iterator reaches it.
    pub fn extract_if<F: FnMut(&K, &mut V) -> bool + Unconditional>(
        &mut self,
        test: F,
    ) -> ExtractIf<'_, K, V, F, S>
        ensures { result ≡ specs.visiting.extracting self test }
    {
        ExtractIf {
            map: &mut self.0,
            slot: 0,
            test,
        }
    }
}

impl<K: Hash, V, S: BuildHasher> HashMap<K, V, S> {
    #[inline]
    pub fn contains_key<Q: HashQuery>(&self, key: Q) -> bool
    where
        K: HashKey<Q>,
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → result ≡ specs.hashed.is_some
                (specs.hashed.lookup self.now (specs.against Q-PartialEq.eq K-Borrow.borrowed key))
        }
    {
        self.0.raw.contains_key(key, &self.0.hasher)
    }

    #[inline]
    pub fn get<Q: HashQuery>(&self, key: Q) -> Option<&V>
    where
        K: HashKey<Q>,
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → specs.hashed.referent result
                ≡ specs.hashed.lookup self.now (specs.against Q-PartialEq.eq K-Borrow.borrowed key)
        }
    {
        self.0.raw.get(key, &self.0.hasher)
    }

    #[inline]
    pub fn get_mut<Q: HashQuery>(&mut self, key: Q) -> Option<&mut V>
    where
        K: HashKey<Q>,
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            let test = specs.against Q-PartialEq.eq K-Borrow.borrowed key in
            specs.hash.IsFunction hashes
            → specs.hashed.Lends K-PartialEq.eq hashes test self.old self.new result
        }
    {
        self.0.raw.get_mut(key, &self.0.hasher)
    }

    /// It panics if two keys lead to one entry.
    pub fn get_disjoint_mut<Q: HashQuery, const N: usize>(
        &mut self,
        keys: [Q; N],
    ) -> [Option<&mut V>; N]
    where
        K: HashKey<Q>,
        ensures {
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → specs.visiting.LendsEach (specs.against Q-PartialEq.eq K-Borrow.borrowed) keys self result
        }
        ensures keeps { specs.hashed.SameKeys self.old self.new }
        panics_only_if {
            specs.visiting.Overlap (specs.against Q-PartialEq.eq K-Borrow.borrowed) keys self.old ⊎ bounds-panic
        }
    {
        self.0.raw.get_disjoint_mut(keys, &self.0.hasher)
    }

    #[inline]
    pub fn remove<Q: HashQuery>(&mut self, key: Q) -> Option<V>
    where
        K: HashKey<Q> + Drop,
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            let test = specs.against Q-PartialEq.eq K-Borrow.borrowed key in
            specs.hash.IsFunction hashes
            → (result ≡ specs.hashed.lookup self.old test)
              × specs.hashed.Assigns K-PartialEq.eq hashes test None self.old self.new
        }
    {
        self.0.raw.remove(key, &self.0.hasher)
    }

    pub fn get_key_value<Q: HashQuery>(&self, key: Q) -> Option<(&K, &V)>
    where
        K: HashKey<Q>,
        ensures key {
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → elim result [ Some it ↦ Some it.0.now | None ↦ None ]
              ≡ specs.hashed.lookup_key self.now (specs.against Q-PartialEq.eq K-Borrow.borrowed key)
        }
        ensures value {
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → elim result [ Some it ↦ Some it.1.now | None ↦ None ]
              ≡ specs.hashed.lookup self.now (specs.against Q-PartialEq.eq K-Borrow.borrowed key)
        }
    {
        self.0.raw.get_key_value(key, &self.0.hasher)
    }

    pub fn remove_entry<Q: HashQuery>(&mut self, key: Q) -> Option<(K, V)>
    where
        K: HashKey<Q>,
        ensures key {
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → elim result [ Some it ↦ Some it.0 | None ↦ None ]
              ≡ specs.hashed.lookup_key self.old (specs.against Q-PartialEq.eq K-Borrow.borrowed key)
        }
        ensures removes {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            let test = specs.against Q-PartialEq.eq K-Borrow.borrowed key in
            specs.hash.IsFunction hashes
            → (elim result [ Some it ↦ Some it.1 | None ↦ None ] ≡ specs.hashed.lookup self.old test)
              × specs.hashed.Assigns K-PartialEq.eq hashes test None self.old self.new
        }
    {
        let slot = self
            .0
            .raw
            .find::<_, S>(hash_with(&self.0.hasher, &key), key)?;
        Some(self.0.take(slot))
    }
}

impl<K: Hash + Eq, V, S: BuildHasher> HashMap<K, V, S> {
    #[inline]
    pub fn reserve(&mut self, additional: usize)
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes → specs.hashed.IsSameMap K-PartialEq.eq hashes self.old self.new
        }
    {
        self.0.raw.make_room(additional, &self.0.hasher);
    }

    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocError>
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes → specs.hashed.IsSameMap K-PartialEq.eq hashes self.old self.new
        }
    {
        self.0.raw.try_reserve(additional, &self.0.hasher)
    }
}

impl<K: Hash + Eq + Drop, V, S: BuildHasher> HashMap<K, V, S> {
    /// If the key is there, it keeps the stored key and returns the old value.
    #[inline]
    pub fn insert(&mut self, key: K, value: V) -> Option<V>
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            let test = K-PartialEq.eq key in
            specs.hash.IsFunction hashes
            → (result ≡ specs.hashed.lookup self.old test)
              × specs.hashed.Assigns K-PartialEq.eq hashes test (Some value) self.old self.new
              × specs.hashed.StoresIfNew K-PartialEq.eq key self.old self.new
        }
    {
        self.0.raw.insert(key, value, &self.0.hasher)
    }

    #[inline]
    pub fn entry(&mut self, key: K) -> Entry<'_, K, V, S>
        ensures writes_back { self.new ≡ result.map.new }
        ensures is_for { specs.hashed.IsFor K-PartialEq.eq key result }
        ensures same {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → specs.hashed.IsSameMap K-PartialEq.eq hashes self.old result.map.old
        }
        ensures is_occupied {
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → specs.hashed.is_occupied result ≡ specs.hashed.is_some (specs.hashed.lookup self.old (K-PartialEq.eq key))
        }
    {
        let hash = hash_with(&self.0.hasher, &key);
        if let Some(slot) = self.0.raw.find::<_, S>(hash, &key) {
            return Entry::Occupied(OccupiedEntry {
                map: &mut self.0,
                slot,
            });
        }
        self.0.make_room(hash, &key);
        Entry::Vacant(VacantEntry {
            map: &mut self.0,
            key,
            hash,
        })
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
        self.0.raw.shrink_to(capacity, &self.0.hasher);
    }
}

impl<K: Hash + Eq, V: PartialEq, S: BuildHasher> PartialEq for HashMap<K, V, S> {
    ghost eq = { specs.hashed.map_eq K-PartialEq.eq V-PartialEq.eq };

    fn eq(&self, other: &Self) -> bool {
        if self.0.hasher.is_fixed() {
            return self.0.raw.equals_valid(&other.0.raw, &other.0.hasher);
        }
        self.0
            .raw
            .equals(&self.0.hasher, &other.0.raw, &other.0.hasher)
    }
}

impl<K: Hash + Eq, V: Eq, S: BuildHasher> Eq for HashMap<K, V, S> {}

impl<K: Hash + HashKey<Q>, V, S: BuildHasher, Q: HashQuery> Index<Q> for HashMap<K, V, S> {
    type Output = V;

    ghost index_gives = {
        λ map key value.
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → specs.hashed.lookup map (specs.against Q-PartialEq.eq K-Borrow.borrowed key) ≡ Some value
    };

    /// Panics if the key is missing.
    fn index(&self, key: Q) -> &V
        panics_only_if {
            (specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
              → specs.hashed.lookup self.now (specs.against Q-PartialEq.eq K-Borrow.borrowed key) ≡ None)
            ⊎ bounds-panic
        }
    {
        self.get(key).expect("no entry found for key")
    }
}

impl<K: Hash + Debug, V: Debug, S: BuildHasher> Debug for HashMap<K, V, S> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

impl<K: Hash, V, S: BuildHasher + Default> Default for HashMap<K, V, S> {
    ghost is_default = { specs.hashed.IsEmptyMap };

    fn default() -> HashMap<K, V, S> {
        HashMap::with_hasher(S::default())
    }
}

impl<K: Hash + Eq + Drop, V: Drop, const N: usize> From<[(K, V); N]> for HashMap<K, V> {
    ghost from_gives = {
        λ items map. (key : K)
            → specs.hashed.lookup map (K-PartialEq.eq key) ≡ specs.hashed.latest K-PartialEq.eq key None items
    };

    fn from(items: [(K, V); N]) -> Self {
        items.into_iter().collect()
    }
}

impl<K: Hash + Eq + Drop, V: Drop, S: BuildHasher> Extend<(K, V)> for HashMap<K, V, S> {
    ghost extend_gives = {
        λ before after.
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → specs.hashed.KeepsStored K-PartialEq.eq before after
    };
    ghost extend_one_gives = {
        λ before item after.
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes → specs.hashed.Inserts K-PartialEq.eq hashes item before after
    };

    #[partial]
    #[never_panics]
    fn extend<I>(&mut self, items: I)
    where
        I: IntoIterator<Item = (K, V)> + Drop,
        I::IntoIter: Drop,
    {
        let items = items.into_iter();
        self.reserve(likely_new(items.size_hint().0, self.is_empty()));
        for (key, value) in items {
            self.insert(key, value);
        }
    }

    #[inline]
    fn extend_one(collection: &mut Self, item: (K, V)) {
        let (key, value) = item;
        collection.insert(key, value);
    }
}

impl<K: Hash + Eq + Drop, V: Drop, S: BuildHasher + Default> FromIterator<(K, V)> for HashMap<
    K,
    V,
    S,
> {
    ghost start_gives = { λ it. (empty : _) × (it ≡ Some empty) × specs.hashed.IsEmptyMap empty };
    ghost collect_one_gives = {
        specs.accumulate.AlwaysTakes λ before item after.
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes → specs.hashed.Inserts K-PartialEq.eq hashes item before after
    };

    #[partial]
    #[never_panics]
    fn from_iter<I>(items: I) -> HashMap<K, V, S>
    where
        I: IntoIterator<Item = (K, V)> + Drop,
        I::IntoIter: Drop,
    {
        let mut collected = Self::with_hasher(S::default());
        collected.extend(items);
        collected
    }

    fn start_collecting() -> Option<Self> {
        Some(Self::with_hasher(S::default()))
    }

    #[inline]
    fn collect_one(collected: &mut Self, item: (K, V), more: usize) -> bool {
        if more != 0 {
            collected.reserve(more.saturating_add(1));
        }
        let (key, value) = item;
        collected.insert(key, value);
        true
    }
}

impl<'a, K: Hash, V, S: BuildHasher> IntoIterator for &'a HashMap<K, V, S> {
    type Item = (&'a K, &'a V);
    type IntoIter = Iter<'a, K, V>;

    ghost into_iter_gives = { λ map made. (made ≡ specs.hashed.entries map.now) × length made < 2 ^ 64 };

    fn into_iter(self) -> Iter<'a, K, V> {
        self.iter()
    }
}

impl<'a, K: Hash, V, S: BuildHasher> IntoIterator for &'a mut HashMap<K, V, S> {
    type Item = (&'a K, &'a mut V);
    type IntoIter = IterMut<'a, K, V>;

    ghost into_iter_gives = { λ map made. specs.iter.LendsAll map made × made.len < 2 ^ 64 };

    fn into_iter(self) -> IterMut<'a, K, V> {
        self.iter_mut()
    }
}

impl<K: Hash, V, S: BuildHasher + Drop> IntoIterator for HashMap<K, V, S> {
    type Item = (K, V);
    type IntoIter = IntoIter<K, V>;

    ghost into_iter_gives = { λ map made. (made ≡ specs.hashed.entries map) × length made < 2 ^ 64 };

    fn into_iter(self) -> IntoIter<K, V> {
        let HashMap(
            LawfulMap {
                raw,
                hasher: _hasher,
            },
        ) = self;
        raw.into_iter()
    }
}

impl<K: Hash, V, S: BuildHasher> HashMap<K, V, S> {
    pub(crate) fn into_loose(self) -> LooseMap<K, V, S> {
        let HashMap(LawfulMap { raw, hasher }) = self;
        LooseMap { raw, hasher }
    }

    pub(crate) fn drain_keys(&mut self) -> IntoKeys<K, V>
        ensures { (result ≡ specs.hashed.entries self.old) × specs.hashed.IsEmptyMap self.new }
        ensures fits { length result < 2 ^ 64 }
    {
        Firsts(self.0.raw.drain())
    }
}

impl<K: Hash + Clone + ExactClone, V: Clone, S: BuildHasher + Clone> Clone for HashMap<K, V, S> {
    ghost is_clone = {
        λ original clone.
          specs.clone.IsEquality K-Clone.is_clone → specs.clone.IsEquality V-Clone.is_clone → clone ≡ original
    };
    ghost exact = { specs.clone.given (specs.clone.both K-Clone.exact V-Clone.exact) λ each _ _ it. it each.0 each.1 };

    fn clone(&self) -> Self {
        HashMap(LawfulMap {
            raw: self.0.raw.duplicate(),
            hasher: self.0.hasher.clone(),
        })
    }
}
