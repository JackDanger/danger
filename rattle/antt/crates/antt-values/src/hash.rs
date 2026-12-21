// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Maps and sets of words, hashed by multiplication. They cannot be walked in table order, which is an accident.
#![expect(clippy::disallowed_types, reason = "the types that wrap them")]

use std::borrow::Borrow;
use std::collections::HashSet;
use std::collections::hash_map::{Entry, HashMap};
use std::hash::{BuildHasherDefault, Hash, Hasher};

#[derive(Clone)]
pub struct Map<K, V>(HashMap<K, V, BuildHasherDefault<Words>>);

#[derive(Clone)]
pub struct Set<K>(HashSet<K, BuildHasherDefault<Words>>);

impl<K, V> Map<K, V> {
    pub fn len(&self) -> usize {
        self.0.len()
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    pub fn capacity(&self) -> usize {
        self.0.capacity()
    }
    pub fn clear(&mut self) {
        self.0.clear()
    }
    /// `look` only looks: it is called in table order.
    pub fn any(&self, look: impl Fn(&K, &V) -> bool) -> bool {
        self.0.iter().any(|(k, v)| look(k, v))
    }
    pub fn retain(&mut self, keep: impl Fn(&K, &V) -> bool) {
        self.0.retain(|k, v| keep(k, v))
    }
    /// In the order of the keys.
    pub fn sorted(&self) -> Vec<(&K, &V)>
    where
        K: Ord,
    {
        let mut all = Vec::from_iter(&self.0);
        all.sort_unstable_by_key(|it| it.0);
        all
    }
}

impl<K: Eq + Hash, V> Map<K, V> {
    #[inline]
    pub fn get<Q: ?Sized + Eq + Hash>(&self, k: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
    {
        self.0.get(k)
    }
    #[inline]
    pub fn get_mut<Q: ?Sized + Eq + Hash>(&mut self, k: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
    {
        self.0.get_mut(k)
    }
    #[inline]
    pub fn contains_key<Q: ?Sized + Eq + Hash>(&self, k: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        self.0.contains_key(k)
    }
    #[inline]
    pub fn remove<Q: ?Sized + Eq + Hash>(&mut self, k: &Q) -> Option<V>
    where
        K: Borrow<Q>,
    {
        self.0.remove(k)
    }
    #[inline]
    pub fn insert(&mut self, k: K, v: V) -> Option<V> {
        self.0.insert(k, v)
    }
    pub fn shrink_to(&mut self, n: usize) {
        self.0.shrink_to(n)
    }
    #[inline]
    pub fn entry(&mut self, k: K) -> Entry<'_, K, V> {
        self.0.entry(k)
    }
}

impl<K> Set<K> {
    pub fn len(&self) -> usize {
        self.0.len()
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    pub fn clear(&mut self) {
        self.0.clear()
    }
    /// `look` only looks: it is called in table order.
    pub fn any(&self, look: impl Fn(&K) -> bool) -> bool {
        self.0.iter().any(look)
    }
    pub fn retain(&mut self, keep: impl Fn(&K) -> bool) {
        self.0.retain(keep)
    }
    /// In order.
    pub fn sorted(&self) -> Vec<K>
    where
        K: Ord + Copy,
    {
        let mut all = Vec::from_iter(self.0.iter().copied());
        all.sort_unstable();
        all
    }
}

impl<K: Eq + Hash> Set<K> {
    #[inline]
    pub fn contains<Q: ?Sized + Eq + Hash>(&self, k: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        self.0.contains(k)
    }
    #[inline]
    pub fn remove<Q: ?Sized + Eq + Hash>(&mut self, k: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        self.0.remove(k)
    }
    pub fn is_disjoint(&self, other: &Self) -> bool {
        self.0.is_disjoint(&other.0)
    }
    pub fn shrink_to(&mut self, n: usize) {
        self.0.shrink_to(n)
    }
    #[inline]
    pub fn insert(&mut self, k: K) -> bool {
        self.0.insert(k)
    }
}

impl<K, V> Default for Map<K, V> {
    fn default() -> Self {
        Map(HashMap::default())
    }
}

impl<K> Default for Set<K> {
    fn default() -> Self {
        Set(HashSet::default())
    }
}

impl<K: Eq + Hash, V> std::ops::Index<&K> for Map<K, V> {
    type Output = V;
    #[inline]
    fn index(&self, k: &K) -> &V {
        &self.0[k]
    }
}

impl<K: Eq + Hash, V> FromIterator<(K, V)> for Map<K, V> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(all: I) -> Self {
        Map(HashMap::from_iter(all))
    }
}

impl<K: Eq + Hash> FromIterator<K> for Set<K> {
    fn from_iter<I: IntoIterator<Item = K>>(all: I) -> Self {
        Set(HashSet::from_iter(all))
    }
}

impl<K: Eq + Hash, V> Extend<(K, V)> for Map<K, V> {
    fn extend<I: IntoIterator<Item = (K, V)>>(&mut self, all: I) {
        self.0.extend(all)
    }
}

impl<K: Eq + Hash> Extend<K> for Set<K> {
    fn extend<I: IntoIterator<Item = K>>(&mut self, all: I) {
        self.0.extend(all)
    }
}

#[derive(Default)]
pub struct Words(u64);

impl Hasher for Words {
    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|&b| self.write_u64(b.into()));
    }
    fn write_u32(&mut self, w: u32) {
        self.write_u64(w.into());
    }
    fn write_usize(&mut self, w: usize) {
        self.write_u64(w as u64);
    }
    fn write_u64(&mut self, w: u64) {
        self.0 = (self.0.rotate_left(26) ^ w).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }
    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }
}

/// A hash of 128 bits, with no key. Callers take it for the bytes: a collision gives a tactic's answer to another call, which the kernel
/// judges.
pub fn wide(bytes: &[u8]) -> [u64; 2] {
    let fold = |a: u64, b: u64| {
        let z = u128::from(a) * u128::from(b);
        z as u64 ^ (z >> 64) as u64
    };
    let (whole, rest) = bytes.as_chunks();
    let last = rest.iter().fold(1, |w, &b| w << 8 | u64::from(b));
    let words = whole.iter().map(|&c| u64::from_le_bytes(c)).chain([last]);
    words.fold([bytes.len() as u64; 2], |[x, y], w| {
        [
            fold(x ^ w, 0x9E37_79B9_7F4A_7C15) ^ w.rotate_left(32),
            fold(y ^ !w, 0x7F4A_7C15_9E37_79B9) ^ x,
        ]
    })
}
