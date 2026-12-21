// Modified by Anthropic, 2026-12-14

//! What the dialect's map and set are built on. Nothing here has a bound, or says that a table is right.

pub use super::methods::ExtractIf;

use super::{IntoIter, IntoKeys, IntoValues, Iter, IterMut, Keys, RawMap, Values, ValuesMut};
use crate::collections::halves::{Firsts, Seconds};
use core::marker::Model;
use core::mem;

#[derive(Clone, Drop)]
pub(crate) struct LooseMap<K, V, S> {
    pub(crate) raw: RawMap<K, V>,
    pub(crate) hasher: S,
}

impl<K, V, S> LooseMap<K, V, S> {
    pub const fn with_hasher(hasher: S) -> Self
        ensures { specs.raw.size result.raw ≡ 0 }
    {
        LooseMap { raw: RawMap::new(), hasher }
    }

    pub fn with_capacity_and_hasher(capacity: usize, hasher: S) -> Self
        ensures { specs.raw.size result.raw ≡ 0 }
    {
        LooseMap { raw: RawMap::with_capacity(capacity), hasher }
    }

    pub fn hasher(&self) -> &S {
        &self.hasher
    }

    pub fn capacity(&self) -> usize {
        self.raw.capacity()
    }

    #[inline]
    pub fn len(&self) -> usize
        ensures { result ≡ specs.raw.size self.now.raw }
    {
        self.raw.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool
        ensures { result ≡ eqb (specs.raw.size self.now.raw) 0 }
    {
        self.raw.len() == 0
    }

    #[inline]
    pub fn iter(&self) -> Iter<'_, K, V> {
        self.raw.iter()
    }

    #[inline]
    pub fn iter_mut(&mut self) -> IterMut<'_, K, V> {
        self.raw.iter_mut()
    }

    pub fn keys(&self) -> Keys<'_, K, V> {
        Keys(self.iter())
    }

    pub fn values(&self) -> Values<'_, K, V> {
        Values(self.iter())
    }

    pub fn values_mut(&mut self) -> ValuesMut<'_, K, V> {
        ValuesMut(self.iter_mut())
    }

    pub fn into_keys(self) -> IntoKeys<K, V>
    where
        K: Drop,
        S: Drop,
    {
        Firsts(self.into_iter())
    }

    pub(crate) fn into_firsts(self) -> Firsts<IntoIter<K, V>>
    where
        S: Drop,
    {
        Firsts(self.into_iter())
    }

    pub(crate) fn drain_firsts(&mut self) -> Firsts<IntoIter<K, V>> {
        Firsts(self.raw.drain())
    }

    pub fn into_values(self) -> IntoValues<K, V>
    where
        K: Drop,
        S: Drop,
    {
        Seconds(self.into_iter())
    }

    #[inline]
    pub fn clear(&mut self)
    where
        K: Drop,
        V: Drop,
    {
        self.raw.clear();
    }

    #[partial]
    #[inline]
    pub fn retain<F: FnMut(&K, &mut V) -> bool + Unconditional + Drop>(&mut self, keep: F)
    where
        K: Drop,
        V: Drop,
    {
        self.raw.retain(keep);
    }

    /// The map is empty at once, and gets a new table of the same capacity.
    #[inline]
    pub fn drain(&mut self) -> IntoIter<K, V>
    where
        K: Drop,
    {
        self.raw.drain()
    }

    /// Removes each entry that passes the test, as the iterator reaches it.
    pub fn extract_if<F: FnMut(&K, &mut V) -> bool + Unconditional>(&mut self, test: F) -> ExtractIf<'_, K, V, F> {
        self.raw.extract_if(test)
    }
}

impl<K, V, S: Drop> IntoIterator for LooseMap<K, V, S> {
    type Item = (K, V);
    type IntoIter = IntoIter<K, V>;

    fn into_iter(self) -> IntoIter<K, V> {
        let LooseMap { raw, hasher: _hasher } = self;
        raw.into_iter()
    }
}

/// A key's place in a map: at its entry, or where there is room for one.
#[derive(Drop)]
pub enum Entry<'a, K, V> {
    Occupied(OccupiedEntry<'a, K, V>),
    Vacant(VacantEntry<'a, K, V>),
}

impl<'a, K, V> Model for Entry<'a, K, V> {
    ghost Value = { specs.raw.Occupied K V ⊎ specs.raw.Vacant K V };
    ghost Occupied = { inl };
    ghost Vacant = { inr };
}

pub struct OccupiedEntry<'a, K, V> {
    pub(super) map: &'a mut RawMap<K, V>,
    pub(super) slot: usize,

    pub(super) ghost is_used: { specs.raw.IsUsed map.old slot },
}

impl<'a, K, V> Model for OccupiedEntry<'a, K, V> {
    ghost Value = { specs.raw.Occupied K V };
    ghost OccupiedEntry = { λ map slot. (map, slot) };
}

unsafe impl<#[may_dangle] 'a, #[may_dangle] K, #[may_dangle] V> Drop for OccupiedEntry<'a, K, V> {
    fn drop(&mut self);
}

#[derive(Drop)]
pub struct VacantEntry<'a, K, V> {
    pub(super) map: &'a mut RawMap<K, V>,
    pub(super) key: K,
    pub(super) hash: u64,

    pub(super) ghost has_room: { 0 < specs.raw.room map.old },
}

impl<'a, K, V> Model for VacantEntry<'a, K, V> {
    ghost Value = { specs.raw.Vacant K V };
    ghost VacantEntry = { λ map key hash. (map, key, hash) };
}

impl<'a, K, V> Entry<'a, K, V> {
    pub fn or_insert(self, value: V) -> &'a mut V
    where
        V: Drop,
    {
        match self {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => entry.insert(value),
        }
    }

    pub fn or_insert_with<F: FnOnce() -> V + Unconditional + Drop>(self, make: F) -> &'a mut V {
        match self {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => entry.insert(make()),
        }
    }

    pub fn or_default(self) -> &'a mut V
    where
        V: Default,
    {
        match self {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => entry.insert(V::default()),
        }
    }

    pub fn and_modify<F: FnOnce(&mut V) + Unconditional + Drop>(mut self, modify: F) -> Self {
        if let Entry::Occupied(entry) = &mut self {
            modify(entry.get_mut());
        }
        self
    }
}

impl<'a, K, V> OccupiedEntry<'a, K, V> {
    pub fn key(&self) -> &K {
        &self.map.used(self.slot).0
    }

    pub fn get(&self) -> &V {
        &self.map.used(self.slot).1
    }

    pub fn get_mut(&mut self) -> &mut V {
        self.map.at_mut(self.slot).1
    }

    pub fn insert(&mut self, value: V) -> V {
        mem::replace(self.get_mut(), value)
    }

    pub fn remove(self) -> V
    where
        K: Drop,
    {
        self.remove_entry().1
    }

    pub fn remove_entry(self) -> (K, V)
        ensures { specs.raw.Takes self.1 result self.0.old self.0.new }
    {
        let OccupiedEntry { map, slot } = self;
        map.take(slot)
    }

    pub fn into_mut(self) -> &'a mut V
        ensures { (key : K) × specs.raw.Writes self.1 (key, result.old) (key, result.new) self.0.old self.0.new }
    {
        let OccupiedEntry { map, slot } = self;
        map.at_mut(slot).1
    }
}

impl<'a, K, V> VacantEntry<'a, K, V> {
    pub fn key(&self) -> &K {
        &self.key
    }

    #[inline]
    pub fn insert(self, value: V) -> &'a mut V {
        self.insert_entry(value).into_mut()
    }
}
