// Modified by Anthropic, 2026-12-14

//! A map that finds a key by its hash. Each entry lies in a slot, and `hash_table.rt` has the bytes that lead there.

mod by_position;
mod cloning;
mod disjoint;
mod entry;
mod equality;
mod growing;
mod iter;
pub(crate) mod lawful;
mod lent;
pub(crate) mod loose;
mod map;
mod methods;
mod random_state;
mod remains;
mod sifting;
mod slots;

pub use core::hash::DefaultHasher;
pub use entry::{Entry, ExtractIf, OccupiedEntry, VacantEntry};
pub use iter::{IntoIter, Iter, IterMut, Keys, Values, ValuesMut};
pub use map::HashMap;
pub use random_state::RandomState;

use crate::alloc::AllocError;
use crate::collections::halves::{Firsts, Seconds};
use crate::collections::hash_table::HashTable;
use crate::collections::{HashKey, HashQuery};
use crate::slot::Slots;
use core::hash::{BuildHasher, Hash, hash_with};
use core::marker::Model;
use core::mem;
use equality::{has_the_rest, match_each};
use remains::Remains;

pub type Drain<'a, K, V> = IntoIter<K, V>;
pub type IntoKeys<K, V> = Firsts<IntoIter<K, V>>;
pub type IntoValues<K, V> = Seconds<IntoIter<K, V>>;

/// A map without its hasher. `specs/Collections/RawMap.antt` has what the rest relies on.
pub(crate) struct RawMap<K, V> {
    table: HashTable,
    slots: Slots<(K, V)>,

    ghost is_laid_out: { specs.hash_slots.IsLaidOut (specs.table.is_used table) table table.len slots },
}

impl<K, V> Model for RawMap<K, V> {
    ghost Value = { specs.raw.Raw K V };
    ghost RawMap = { λ table slots. record { table = table; slots = slots } };
}

unsafe impl<#[may_dangle] K: Drop, #[may_dangle] V: Drop> Drop for RawMap<K, V> {
    ghost dropped = { λ it. specs.dropping.AllEntries (specs.raw.entries it) K-Drop.dropped V-Drop.dropped };

    fn drop(&mut self)
        total_if {
            specs.dropping.AllEntries (specs.raw.entries self)
                (K-Drop.drop-total_if this-call) (V-Drop.drop-total_if this-call)
        }
        panics_only_if {
            specs.dropping.AnyPanics (specs.raw.entries self)
                (K-Drop.drop-allows this-call) (V-Drop.drop-allows this-call)
        }
        spec defaults {
            record {
                ends = λ bounds _ it _. ((bounds.0).0 it.0, (bounds.1.0).0 it.1);
                panics = λ (_, it, _, cause). elim cause [
                    | inl key ↦ inl (inl (it.0, key))
                    | inr value ↦ inr (inl (inl (it.1, value)))
                ];
            }
        }
    {
        if self.table.len() > 0 && (mem::needs_drop::<K>() || mem::needs_drop::<V>()) {
            self.swap_entries(HashTable::new(), Slots::new()).clear();
        }
    }
}

impl<K: Clone, V: Clone> Clone for RawMap<K, V> {
    ghost is_clone = {
        λ original clone.
          specs.clone.IsEquality K-Clone.is_clone
          → specs.raw.KeepsKeys original clone
            × (specs.clone.IsEquality V-Clone.is_clone → specs.raw.entries clone ≡ specs.raw.entries original)
    };

    #[inline]
    fn clone(&self) -> RawMap<K, V> {
        self.duplicate()
    }
}

impl<K, V> RawMap<K, V> {
    pub(crate) const fn new() -> RawMap<K, V>
        ensures { specs.raw.IsEmpty result }
    {
        RawMap { table: HashTable::new(), slots: Slots::new() }
    }

    pub(crate) fn with_capacity(capacity: usize) -> RawMap<K, V>
        ensures { specs.raw.IsEmpty result }
    {
        let table = HashTable::with_capacity(capacity);
        let slots = Slots::with_capacity(table.slots());
        RawMap { table, slots }
    }

    pub(crate) fn len(&self) -> usize
        ensures { result ≡ specs.raw.size self.now }
    {
        self.table.len()
    }

    pub(crate) fn destroy_empty(mut self)
        requires { specs.raw.size self ≡ 0 }
    {
        self.take_entries(HashTable::new());
        forget(self);
    }

    pub(crate) fn clear(&mut self)
    where
        K: Drop,
        V: Drop,
        ensures { specs.raw.IsEmpty self.new }
        ensures drops { specs.dropping.AllEntries (specs.raw.entries self.old) K-Drop.dropped V-Drop.dropped }
    {
        if self.table.len() == 0 {
            return;
        }
        let mut rest = self.take_entries(HashTable::new());
        if mem::needs_drop::<K>() || mem::needs_drop::<V>() {
            rest.clear();
        }

        let Remains { mut table, slots, cursor: _, len: _ } = rest;
        table.clear();
        self.table = table;
        self.slots = slots.vacated();
    }

    #[inline]
    pub(crate) fn contains_key<Q: HashQuery, S: BuildHasher>(&self, key: Q, hasher: &S) -> bool
    where
        K: HashKey<Q>,
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.raw.IsValid K-PartialEq.eq hashes self.now
            → result ≡ specs.hashed.is_some
                (specs.hashed.lookup (specs.raw.entries self.now) (specs.against Q-PartialEq.eq K-Borrow.borrowed key))
        }
    {
        self.find::<_, S>(hash_with(hasher, &key), key).is_some()
    }

    #[inline]
    pub(crate) fn get<Q: HashQuery, S: BuildHasher>(&self, key: Q, hasher: &S) -> Option<&V>
    where
        K: HashKey<Q>,
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.raw.IsValid K-PartialEq.eq hashes self.now
            → specs.hashed.referent result
                ≡ specs.hashed.lookup (specs.raw.entries self.now) (specs.against Q-PartialEq.eq K-Borrow.borrowed key)
        }
    {
        let Some(slot) = self.find::<_, S>(hash_with(hasher, &key), key) else { return None };
        Some(&self.used(slot).1)
    }

    #[inline]
    pub(crate) fn get_mut<Q: HashQuery, S: BuildHasher>(&mut self, key: Q, hasher: &S) -> Option<&mut V>
    where
        K: HashKey<Q>,
        ensures lends {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            let test = specs.against Q-PartialEq.eq K-Borrow.borrowed key in
            specs.raw.IsValid K-PartialEq.eq hashes self.old
            → specs.hashed.Lends K-PartialEq.eq hashes test
                (specs.raw.entries self.old) (specs.raw.entries self.new) result
        }
        ensures keys { specs.raw.KeepsKeys self.old self.new }
    {
        let Some(slot) = self.find::<_, S>(hash_with(hasher, &key), key) else { return None };
        Some(self.at_mut(slot).1)
    }

    pub(crate) fn remove<Q: HashQuery, S: BuildHasher>(&mut self, key: Q, hasher: &S) -> Option<V>
    where
        K: HashKey<Q> + Drop,
        ensures removes {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            let test = specs.against Q-PartialEq.eq K-Borrow.borrowed key in
            specs.raw.IsValid K-PartialEq.eq hashes self.old
            → (result ≡ specs.hashed.lookup (specs.raw.entries self.old) test)
              × specs.hashed.Assigns K-PartialEq.eq hashes test None
                  (specs.raw.entries self.old) (specs.raw.entries self.new)
        }
        ensures hashes { specs.raw.KeepsHashes self.old self.new }
    {
        let Some(slot) = self.find::<_, S>(hash_with(hasher, &key), key) else { return None };
        Some(self.take(slot).1)
    }

    pub(crate) fn drain(&mut self) -> IntoIter<K, V>
        ensures entries { result ≡ specs.raw.entries self.old }
        ensures empty { specs.raw.IsEmpty self.new }
        ensures fits { length result < 2 ^ 64 }
    {
        let empty = RawMap::with_capacity(self.capacity());
        mem::replace(self, empty).into_iter()
    }
}

impl<K: Hash + Eq, V> RawMap<K, V> {
    #[inline]
    fn make_room<S: BuildHasher>(&mut self, additional: usize, hasher: &S)
        ensures room { additional ≤ specs.raw.room self.new }
        ensures keeps { specs.raw.Rehashes (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) self.old self.new }
    {
        self.reserve_by(additional, |key: &K| -> u64
            ensures { specs.hash.Hashes S-BuildHasher.starts K-Hash.hash key.now result }
        { hash_with(hasher, key) });
    }

    fn try_reserve<S: BuildHasher>(&mut self, additional: usize, hasher: &S) -> Result<(), AllocError>
        ensures { specs.raw.Rehashes (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) self.old self.new }
    {
        self.try_reserve_by(additional, |key: &K| -> u64
            ensures { specs.hash.Hashes S-BuildHasher.starts K-Hash.hash key.now result }
        { hash_with(hasher, key) })
    }

    fn shrink_to<S: BuildHasher>(&mut self, capacity: usize, hasher: &S)
        ensures keeps { specs.raw.Rehashes (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) self.old self.new }
    {
        self.shrink_by(capacity, |key: &K| -> u64
            ensures { specs.hash.Hashes S-BuildHasher.starts K-Hash.hash key.now result }
        { hash_with(hasher, key) });
    }
}

impl<K: Hash + Eq + Drop, V> RawMap<K, V> {
    pub(crate) fn insert<S: BuildHasher>(&mut self, key: K, value: V, hasher: &S) -> Option<V>
        ensures inserts {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            let test = K-PartialEq.eq key in
            specs.raw.IsValid K-PartialEq.eq hashes self.old
            → (result ≡ specs.hashed.lookup (specs.raw.entries self.old) test)
              × specs.hashed.Assigns K-PartialEq.eq hashes test (Some value)
                  (specs.raw.entries self.old) (specs.raw.entries self.new)
              × specs.hashed.StoresIfNew K-PartialEq.eq key (specs.raw.entries self.old) (specs.raw.entries self.new)
        }
        ensures hashes {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.raw.IsHashed hashes self.old → specs.raw.IsHashed hashes self.new
        }
    {
        let hash = hash_with(hasher, &key);
        let Some(slot) = self.find::<_, S>(hash, &key) else {
            self.make_room(1, hasher);
            self.put(hash, (key, value));
            return None;
        };
        Some(mem::replace(self.at_mut(slot).1, value))
    }
}

/// For a hasher that isn't known to be fixed, whose table may be wrong. So it marks the
/// entries that it matches, and searches the whole map once before it says no. In a valid map it still
/// compares each value at most once.
impl<K: Hash + Eq, V: PartialEq> RawMap<K, V> {
    fn equals<S: BuildHasher>(&self, hasher: &S, other: &RawMap<K, V>, other_hasher: &S) -> bool
        ensures {
            result ≡ specs.hashed.map_eq K-PartialEq.eq V-PartialEq.eq
                (specs.raw.entries self.now) (specs.raw.entries other.now)
        }
    {
        if self.len() != other.len() {
            return false;
        }
        let Some(marks) = match_each(self, other, hasher) else {
            return false;
        };
        has_the_rest(other, self, marks.as_slice(), other_hasher)
    }
}

impl<K, V> IntoIterator for RawMap<K, V> {
    type Item = (K, V);
    type IntoIter = IntoIter<K, V>;

    ghost into_iter_gives = { λ map made. (made ≡ specs.raw.entries map) × length made < 2 ^ 64 };

    fn into_iter(mut self) -> IntoIter<K, V> {
        let _len = self.table.len();
        let entries = self.take_entries(HashTable::new());
        // It is empty now, and has no memory.
        forget(self);
        IntoIter(entries)
    }
}

/// How much room to make for items that follow. In a map that has keys, about half are taken to be new.
#[inline]
pub(crate) fn likely_new(items: usize, is_empty: bool) -> usize {
    if is_empty { items } else { items - items / 2 }
}

/// Unlike `mem::forget`, it asks for no `Drop`.
#[inline]
pub(super) fn forget<T>(value: T) {
    crate::intrinsics::forget(value)
}
