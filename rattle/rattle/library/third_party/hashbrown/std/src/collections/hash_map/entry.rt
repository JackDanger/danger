// Modified by Anthropic, 2026-12-14

//! What holds a position in a map. `loose.rt` has the dialect's twins of these.

use super::lawful::LawfulMap;
use core::hash::{BuildHasher, FoldState, Hash};
use core::marker::Model;
use core::mem;

/// A key's place in a map: at its entry, or where there is room for one.
#[keyed_by(Eq, Hash, BuildHasher)]
pub enum Entry<'a, K: Hash, V, S: BuildHasher = FoldState> {
    Occupied(OccupiedEntry<'a, K, V, S>),
    Vacant(VacantEntry<'a, K, V, S>),
}

impl<'a, K: Hash, V, S: BuildHasher> Model for Entry<'a, K, V, S> {
    ghost Value = { specs.hashed.Entry K V };
    ghost Occupied = { specs.hashed.occupied };
    ghost Vacant = { specs.hashed.vacant };
}

unsafe impl<
    #[may_dangle] 'a,
    level m,
    #[may_dangle] K: Hash + Drop<m>,
    #[may_dangle] V,
    #[may_dangle] S: BuildHasher,
> Drop<m> for Entry<'a, K, V, S> {
    ghost dropped = { λ it. Lift {0, m} (it.map.new ≡ it.map.old) };

    fn drop(&mut self);
}

#[keyed_by(Eq, Hash, BuildHasher)]
pub struct OccupiedEntry<'a, K: Hash, V, S: BuildHasher = FoldState> {
    pub(super) map: &'a mut LawfulMap<K, V, S>,
    pub(super) slot: usize,

    pub(super) ghost is_used: { specs.raw.IsUsed map.old slot },
}

impl<'a, K: Hash, V, S: BuildHasher> Model for OccupiedEntry<'a, K, V, S> {
    ghost Value = { specs.hashed.Occupied K V };
    ghost OccupiedEntry = {
        λ map slot. record { map = specs.raw.borrowed map; index = specs.raw.index_of map.old slot }
    };
}

unsafe impl<
    #[may_dangle] 'a,
    level m,
    #[may_dangle] K: Hash,
    #[may_dangle] V,
    #[may_dangle] S: BuildHasher,
> Drop<m> for OccupiedEntry<'a, K, V, S> {
    ghost dropped = { λ it. Lift {0, m} (it.map.new ≡ it.map.old) };

    fn drop(&mut self);
}

#[keyed_by(Eq, Hash, BuildHasher)]
pub struct VacantEntry<'a, K: Hash, V, S: BuildHasher = FoldState> {
    pub(super) map: &'a mut LawfulMap<K, V, S>,
    pub(super) key: K,
    pub(super) hash: u64,

    pub(super) ghost has_room: { 0 < specs.raw.room map.old },
    pub(super) ghost is_new: {
        specs.raw.IsNew K-PartialEq.eq (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) map.old key hash
    },
}

impl<'a, K: Hash, V, S: BuildHasher> Model for VacantEntry<'a, K, V, S> {
    ghost Value = { specs.hashed.Vacant K V };
    ghost VacantEntry = { λ map key _. record { map = specs.raw.borrowed map; key = key } };
}

unsafe impl<
    #[may_dangle] 'a,
    level m,
    #[may_dangle] K: Hash + Drop<m>,
    #[may_dangle] V,
    #[may_dangle] S: BuildHasher,
> Drop<m> for VacantEntry<'a, K, V, S> {
    ghost dropped = { λ it. Lift {0, m} (it.map.new ≡ it.map.old) };

    fn drop(&mut self);
}

impl<'a, K: Hash, V, S: BuildHasher> Entry<'a, K, V, S> {
    pub fn or_insert(self, value: V) -> &'a mut V
    where
        V: Drop,
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → (key : K) → specs.hashed.IsFor K-PartialEq.eq key self
            → specs.hashed.Gives K-PartialEq.eq hashes key (λ it. it ≡ value) self.map.old self.map.new result
        }
    {
        match self {
            Entry::Occupied(entry) => return entry.into_mut(),
            Entry::Vacant(entry) => entry.insert(value),
        }
    }

    pub fn or_insert_with<F: FnOnce() -> V + Unconditional + Drop>(self, make: F) -> &'a mut V
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → (key : K) → specs.hashed.IsFor K-PartialEq.eq key self
            → specs.hashed.Gives K-PartialEq.eq hashes key (λ _. ⊤) self.map.old self.map.new result
              × (specs.hashed.lookup self.map.old (K-PartialEq.eq key) ≡ None → F-FnOnce.post make tt result.old)
        }
    {
        match self {
            Entry::Occupied(entry) => return entry.into_mut(),
            Entry::Vacant(entry) => entry.insert(make()),
        }
    }

    pub fn or_default(self) -> &'a mut V
    where
        V: Default,
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → (key : K) → specs.hashed.IsFor K-PartialEq.eq key self
            → specs.hashed.Gives K-PartialEq.eq hashes key V-Default.is_default self.map.old self.map.new result
        }
    {
        match self {
            Entry::Occupied(entry) => return entry.into_mut(),
            Entry::Vacant(entry) => entry.insert(V::default()),
        }
    }

    pub fn and_modify<F: FnOnce(&mut V) + Unconditional + Drop>(mut self, modify: F) -> Self
        ensures value {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → (key : K) → specs.hashed.IsFor K-PartialEq.eq key self
            → specs.hashed.Modifies K-PartialEq.eq hashes key (λ it. F-FnOnce.post modify it tt) self result
        }
        ensures goes_on { specs.hashed.GoesOn K-PartialEq.eq self result }
        ensures is_occupied { specs.hashed.is_occupied result ≡ specs.hashed.is_occupied self }
    {
        if let Entry::Occupied(entry) = &mut self {
            modify(entry.get_mut());
        }
        self
    }
}

impl<'a, K: Hash, V, S: BuildHasher> OccupiedEntry<'a, K, V, S> {
    pub fn key(&self) -> &K
        ensures {
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → (key : K) → specs.hashed.IsOf K-PartialEq.eq key self.now
            → specs.hashed.lookup_key self.now.map.old (K-PartialEq.eq key) ≡ Some result.now
        }
    {
        &self.map.raw.used(self.slot).0
    }

    pub fn get(&self) -> &V
        ensures {
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → (key : K) → specs.hashed.IsOf K-PartialEq.eq key self.now
            → specs.hashed.lookup self.now.map.old (K-PartialEq.eq key) ≡ Some result.now
        }
    {
        &self.map.raw.used(self.slot).1
    }

    pub fn get_mut(&mut self) -> &mut V
        ensures value {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → (key : K) → specs.hashed.IsOf K-PartialEq.eq key self.old
            → specs.hashed.Gives K-PartialEq.eq hashes key (λ _. ⊥) self.old.map.old self.new.map.old result
        }
        ensures goes_on {
            specs.hashed.GoesOn K-PartialEq.eq (specs.hashed.occupied self.old) (specs.hashed.occupied self.new)
        }
    {
        self.map.value_at(self.slot)
    }

    pub fn insert(&mut self, value: V) -> V
        ensures value {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → (key : K) → specs.hashed.IsOf K-PartialEq.eq key self.old
            → (specs.hashed.lookup self.old.map.old (K-PartialEq.eq key) ≡ Some result)
              × specs.hashed.Assigns K-PartialEq.eq hashes (K-PartialEq.eq key) (Some value)
                  self.old.map.old self.new.map.old
        }
        ensures goes_on {
            specs.hashed.GoesOn K-PartialEq.eq (specs.hashed.occupied self.old) (specs.hashed.occupied self.new)
        }
    {
        mem::replace(self.get_mut(), value)
    }

    pub fn remove(self) -> V
    where
        K: Drop,
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → (key : K) → specs.hashed.IsOf K-PartialEq.eq key self
            → (specs.hashed.lookup self.map.old (K-PartialEq.eq key) ≡ Some result)
              × specs.hashed.Assigns K-PartialEq.eq hashes (K-PartialEq.eq key) None self.map.old self.map.new
        }
    {
        self.remove_entry().1
    }

    pub fn remove_entry(self) -> (K, V)
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → (key : K) → specs.hashed.IsOf K-PartialEq.eq key self
            → (specs.hashed.lookup_key self.map.old (K-PartialEq.eq key) ≡ Some result.0)
              × (specs.hashed.lookup self.map.old (K-PartialEq.eq key) ≡ Some result.1)
              × specs.hashed.Assigns K-PartialEq.eq hashes (K-PartialEq.eq key) None self.map.old self.map.new
        }
    {
        let OccupiedEntry { map, slot } = self;
        map.take(slot)
    }

    pub fn into_mut(self) -> &'a mut V
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → (key : K) → specs.hashed.IsOf K-PartialEq.eq key self
            → specs.hashed.Gives K-PartialEq.eq hashes key (λ _. ⊥) self.map.old self.map.new result
        }
    {
        let OccupiedEntry { map, slot } = self;
        map.value_at(slot)
    }
}

impl<'a, K: Hash, V, S: BuildHasher> VacantEntry<'a, K, V, S> {
    pub fn key(&self) -> &K
        ensures key { result.now ≡ self.now.key }
        ensures is_new {
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → specs.hashed.lookup_key self.now.map.old (K-PartialEq.eq self.now.key) ≡ None
        }
    {
        &self.key
    }

    #[inline]
    pub fn insert(self, value: V) -> &'a mut V
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → specs.hashed.Gives K-PartialEq.eq hashes self.key (λ it. it ≡ value) self.map.old self.map.new result
        }
    {
        let VacantEntry { map, key, hash } = self;
        let slot = map.put(hash, (key, value));
        map.value_at(slot)
    }
}

#[keyed_by(Eq, Hash, BuildHasher)]
pub struct ExtractIf<'a, K: Hash, V, F, S: BuildHasher = FoldState> {
    pub(super) map: &'a mut LawfulMap<K, V, S>,
    pub(super) slot: usize,
    pub(super) test: F,
}

impl<'a, K: Hash, V, F, S: BuildHasher> Model for ExtractIf<'a, K, V, F, S> {
    ghost Value = { specs.visiting.Extracting K V F };
    ghost ExtractIf = { λ map slot test. specs.raw.extracting map slot test };
}

unsafe impl<
    #[may_dangle] 'a,
    level m,
    #[may_dangle] K: Hash,
    #[may_dangle] V,
    #[may_dangle] F: Drop<m>,
    #[may_dangle] S: BuildHasher,
> Drop<m> for ExtractIf<'a, K, V, F, S> {
    ghost dropped = { λ it. Lift {0, m} (it.new ≡ it.now.map) × F-Drop.dropped it.now.test };

    fn drop(&mut self);
}

impl<
    K: Hash,
    V,
    F: FnMut(&K, &mut V) -> bool + Unconditional,
    S: BuildHasher,
> Iterator for ExtractIf<'_, K, V, F, S> {
    type Item = (K, V);

    ghost next_gives = { specs.visiting.Extracts F-FnMut.post };
    ghost remaining = { specs.distinct.untested F-FnMut.post };

    fn next(&mut self) -> Option<(K, V)> {
        self.map.raw.extract(&mut self.slot, &mut self.test)
    }
}

impl<'a, K: Hash, V, S: BuildHasher> Entry<'a, K, V, S> {
    /// The stored key if there is one, or else the key that `entry` was given.
    pub fn key(&self) -> &K
        ensures {
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → (key : K) → specs.hashed.IsFor K-PartialEq.eq key self.now
            → result.now
              ≡ elim (specs.hashed.lookup_key self.now.map.old (K-PartialEq.eq key)) [ Some own ↦ own | None ↦ key ]
        }
    {
        match self {
            Entry::Occupied(entry) => entry.key(),
            Entry::Vacant(entry) => entry.key(),
        }
    }

    pub fn or_insert_with_key<F: FnOnce(&K) -> V + Unconditional + Drop>(self, make: F) -> &'a mut V
        ensures value {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → (key : K) → specs.hashed.IsFor K-PartialEq.eq key self
            → specs.hashed.Gives K-PartialEq.eq hashes key (λ _. ⊤) self.map.old self.map.new result
              × (specs.hashed.lookup self.map.old (K-PartialEq.eq key) ≡ None
                → F-FnOnce.post make (record { now = key }) result.old)
        }
    {
        match self {
            Entry::Occupied(entry) => return entry.into_mut(),
            Entry::Vacant(entry) => {
                let value = make(entry.key());
                entry.insert(value)
            }
        }
    }

    pub fn insert_entry(self, value: V) -> OccupiedEntry<'a, K, V, S>
    where
        V: Drop,
        ensures value {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → (key : K) → specs.hashed.IsFor K-PartialEq.eq key self
            → specs.hashed.Inserts K-PartialEq.eq hashes (key, value) self.map.old result.map.old
        }
        ensures goes_on { specs.hashed.GoesOn K-PartialEq.eq self (specs.hashed.occupied result) }
    {
        match self {
            Entry::Occupied(mut entry) => {
                entry.insert(value);
                return entry;
            }
            Entry::Vacant(entry) => entry.insert_entry(value),
        }
    }
}

impl<'a, K: Hash, V, S: BuildHasher> VacantEntry<'a, K, V, S> {
    pub fn into_key(self) -> K
        ensures key { result ≡ self.key }
        ensures same { self.map.new ≡ self.map.old }
    {
        let VacantEntry {
            map: _map,
            key,
            hash: _,
        } = self;
        key
    }

    pub fn insert_entry(self, value: V) -> OccupiedEntry<'a, K, V, S>
        ensures value {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → specs.hashed.Inserts K-PartialEq.eq hashes (self.key, value) self.map.old result.map.old
        }
        ensures goes_on { specs.hashed.GoesOn K-PartialEq.eq (specs.hashed.vacant self) (specs.hashed.occupied result) }
    {
        let VacantEntry { map, key, hash } = self;
        let slot = map.put(hash, (key, value));
        OccupiedEntry { map, slot }
    }
}
