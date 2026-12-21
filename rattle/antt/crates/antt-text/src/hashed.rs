// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Hash maps and sets that cannot be walked in table order.
//!
//! The order in which `std`'s `HashMap` and `HashSet` hand out their entries is an accident: of the
//! hasher's seed, of the table's layout in this version of `std`, of the history of inserts and
//! removals, of the capacity a cleared table kept. Anything that follows it (which error is
//! named, the order arena nodes are built in and so step counts and cache bytes) is then an
//! accident too. [`Map`] and [`Set`] are `std`'s tables behind a type with the lookups and edits
//! antt uses and NO iteration: no `iter`, `keys`, `values`, `drain` or `IntoIterator`. In its place:
//!
//! - a walk in the order of the keys ([`Map::sorted`], [`Map::into_sorted`]), or of a rank and
//!   then the keys ([`Map::sorted_by_key`]);
//! - questions whose answer has no order ([`Map::any`], [`Map::sum`], [`Map::least`]);
//! - edits of the whole table ([`Map::retain`], [`Map::for_each_value_mut`], [`Map::absorb`],
//!   [`Map::map_values`], [`Map::rekeyed`]).
//!
//! What this does not close. But for [`Map::rekeyed`]'s, which is called in key order, the
//! closures those take are called in table order, and `any` stops at the first yes. They are
//! `Fn`, so that one cannot write to what it captured; but it can
//! still show the order through a cell, or through `Terms::add`, which takes `&self` and builds a
//! node. They are for closures that only look: one that builds, prints, counts steps or fails
//! wants a sorted walk. The keys' and values' own `Clone`, `Drop`,
//! `PartialEq`, `Hash` and `Ord` are likewise called in an order that follows the table, when
//! a table is copied, dropped, compared, grown or sorted. And [`Map::capacity`] tells a table's history, though not its order. What
//! needs to be walked often, in order, wants a `BTreeMap` or a vector in the first place.
//!
//! The hasher. By default the kernel's fixed one ([`FixedState`]), seeded by nothing and cheap:
//! for keys that are antt's own (ids, positions). For keys that a text chooses (names, strings,
//! what is built of them), `std`'s seeded one ([`TextMap`], [`TextSet`]), which a text cannot make
//! collide. A seed is no harm to
//! reproducibility behind these types, since it can show only through an order, and the order
//! cannot be walked. It does sharpen what is left open above: on the fixed hasher the order a
//! closure might show is the same in every run of one build; on the seeded one it differs from
//! run to run.
//! `clippy.toml` holds the rule: in `antt-text`,
//! `antt-elab` and `antt` it forbids `std`'s two types. The types stand in this crate because it is
//! the lowest one outside the trusted base: it uses them, and so do `antt-elab` and `antt` above
//! it. The kernel does not.

#![expect(
    clippy::disallowed_types,
    reason = "the one place that names std's tables: the types that wrap them"
)]

use antt_terms::store::FixedState;
use std::borrow::Borrow;
use std::collections::hash_map::{self, HashMap};
use std::collections::{HashSet, TryReserveError};
use std::fmt;
use std::hash::{BuildHasher, Hash};

/// A hash map with no iteration (see the module).
#[derive(Clone)]
pub struct Map<K, V, S = FixedState>(HashMap<K, V, S>);

/// A hash set with no iteration (see the module).
#[derive(Clone)]
pub struct Set<T, S = FixedState>(HashSet<T, S>);

/// `std`'s hasher, seeded anew in every process: for a table whose keys a TEXT chooses (names,
/// strings). On the fixed hasher a text can choose forty thousand names with one hash, and then
/// every lookup walks them all (see the module).
pub type Seeded = std::collections::hash_map::RandomState;

/// A [`Map`] keyed on what a text chooses.
pub type TextMap<K, V> = Map<K, V, Seeded>;

/// A [`Set`] of what a text chooses.
pub type TextSet<T> = Set<T, Seeded>;

impl<K, V, S: Default> Default for Map<K, V, S> {
    fn default() -> Self {
        Map(HashMap::default())
    }
}

impl<T, S: Default> Default for Set<T, S> {
    fn default() -> Self {
        Set(HashSet::default())
    }
}

/// (On the default hasher alone, as `std`'s `new` is, so that `Map::new()` needs no annotation; a
/// [`TextMap`] is made by `default()`.)
impl<K, V> Map<K, V> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_capacity(n: usize) -> Self {
        Map(HashMap::with_capacity_and_hasher(n, FixedState::default()))
    }
}

impl<K, V, S> Map<K, V, S> {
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

    /// Whether some entry satisfies `look`, which only looks (see the module).
    pub fn any(&self, look: impl Fn(&K, &V) -> bool) -> bool {
        self.0.iter().any(|(k, v)| look(k, v))
    }

    /// The sum of `measure` over the entries. (Integers: a sum of floats depends on its order.)
    pub fn sum(&self, measure: impl Fn(&K, &V) -> usize) -> usize {
        self.0.iter().map(|(k, v)| measure(k, v)).sum()
    }

    /// Of the entries that satisfy `look`, which only looks, the one with the least key. For a
    /// search whose match is unique by an invariant kept elsewhere: if the invariant goes, the
    /// answer is still the same from run to run.
    pub fn least(&self, look: impl Fn(&K, &V) -> bool) -> Option<(&K, &V)>
    where
        K: Ord,
    {
        (self.0.iter().filter(|(k, v)| look(k, v))).min_by(|a, b| a.0.cmp(b.0))
    }

    /// Keeps the entries `keep` says to. It may alter the value it is shown, and only looks at
    /// anything else.
    pub fn retain(&mut self, keep: impl Fn(&K, &mut V) -> bool) {
        self.0.retain(keep)
    }

    /// Lets `alter` alter each value in turn; it only looks at anything else.
    pub fn for_each_value_mut(&mut self, alter: impl Fn(&K, &mut V)) {
        for (k, v) in &mut self.0 {
            alter(k, v);
        }
    }

    /// The entries in the order of their keys.
    pub fn sorted(&self) -> std::vec::IntoIter<(&K, &V)>
    where
        K: Ord,
    {
        let mut v: Vec<(&K, &V)> = self.0.iter().collect();
        v.sort_unstable_by(|a, b| a.0.cmp(b.0));
        v.into_iter()
    }

    /// The entries whose key `keep` accepts, in the order of their keys; `keep` only looks.
    pub fn sorted_where(&self, keep: impl Fn(&K) -> bool) -> std::vec::IntoIter<(&K, &V)>
    where
        K: Ord,
    {
        let mut v: Vec<(&K, &V)> = self.0.iter().filter(|e| keep(e.0)).collect();
        v.sort_unstable_by(|a, b| a.0.cmp(b.0));
        v.into_iter()
    }

    /// The entries themselves, in the order of their keys.
    pub fn into_sorted(self) -> std::vec::IntoIter<(K, V)>
    where
        K: Ord,
    {
        let mut v: Vec<(K, V)> = self.0.into_iter().collect();
        v.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        v.into_iter()
    }

    /// The entries in the order of `rank`, which only looks; those of one rank in the order of
    /// their keys.
    pub fn sorted_by_key<R: Ord>(
        &self,
        rank: impl Fn(&K, &V) -> R,
    ) -> impl Iterator<Item = (&K, &V)>
    where
        K: Ord,
    {
        let mut v: Vec<(R, (&K, &V))> = self.0.iter().map(|e| (rank(e.0, e.1), e)).collect();
        v.sort_unstable_by(|a, b| (&a.0, a.1.0).cmp(&(&b.0, b.1.0)));
        v.into_iter().map(|(_, e)| e)
    }
}

impl<K: Eq + Hash, V, S: BuildHasher> Map<K, V, S> {
    pub fn try_reserve(&mut self, more: usize) -> Result<(), TryReserveError> {
        self.0.try_reserve(more)
    }

    pub fn get<Q: ?Sized + Eq + Hash>(&self, k: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
    {
        self.0.get(k)
    }

    pub fn get_mut<Q: ?Sized + Eq + Hash>(&mut self, k: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
    {
        self.0.get_mut(k)
    }

    pub fn contains_key<Q: ?Sized + Eq + Hash>(&self, k: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        self.0.contains_key(k)
    }

    pub fn insert(&mut self, k: K, v: V) -> Option<V> {
        self.0.insert(k, v)
    }

    pub fn remove<Q: ?Sized + Eq + Hash>(&mut self, k: &Q) -> Option<V>
    where
        K: Borrow<Q>,
    {
        self.0.remove(k)
    }

    pub fn entry(&mut self, k: K) -> hash_map::Entry<'_, K, V> {
        self.0.entry(k)
    }

    /// Takes in every entry of `other`; where both have a key, `other`'s value stands (under the
    /// key that was there, should equal keys differ in anything).
    pub fn absorb(&mut self, other: Map<K, V, S>) {
        self.0.extend(other.0)
    }

    /// The same keys, each with what `turn` makes of its value; `turn` only looks at anything else.
    pub fn map_values<V2>(self, turn: impl Fn(&K, V) -> V2) -> Map<K, V2, S>
    where
        S: Default,
    {
        let turned = self.0.into_iter().map(|(k, v)| {
            let v = turn(&k, v);
            (k, v)
        });
        Map(turned.collect())
    }

    /// The entries under other keys, without those `turn` drops. They are taken in the order of
    /// their old keys, so that of two sent to one key the later's value stands.
    pub fn rekeyed<K2: Eq + Hash>(self, mut turn: impl FnMut(K) -> Option<K2>) -> Map<K2, V, S>
    where
        K: Ord,
        S: Default,
    {
        (self.into_sorted().filter_map(|(k, v)| Some((turn(k)?, v)))).collect()
    }
}

impl<K: Eq + Hash + Borrow<Q>, Q: ?Sized + Eq + Hash, V, S: BuildHasher> std::ops::Index<&Q>
    for Map<K, V, S>
{
    type Output = V;
    fn index(&self, k: &Q) -> &V {
        &self.0[k]
    }
}

impl<K: Eq + Hash, V, S: BuildHasher + Default> FromIterator<(K, V)> for Map<K, V, S> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(entries: I) -> Self {
        Map(entries.into_iter().collect())
    }
}

impl<K: Eq + Hash, V, S: BuildHasher> Extend<(K, V)> for Map<K, V, S> {
    fn extend<I: IntoIterator<Item = (K, V)>>(&mut self, entries: I) {
        self.0.extend(entries)
    }
}

impl<K: Eq + Hash, V: PartialEq, S: BuildHasher> PartialEq for Map<K, V, S> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl<K: Eq + Hash, V: Eq, S: BuildHasher> Eq for Map<K, V, S> {}

/// In the order of the keys: a `Debug` text is compared, hashed and read like any other output.
impl<K: Ord + fmt::Debug, V: fmt::Debug, S> fmt::Debug for Map<K, V, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.sorted()).finish()
    }
}

/// (As [`Map::new`].)
impl<T> Set<T> {
    pub fn new() -> Self {
        Self::default()
    }
}

impl<T, S> Set<T, S> {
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

    /// Whether some member satisfies `look`, which only looks (see the module).
    pub fn any(&self, look: impl Fn(&T) -> bool) -> bool {
        self.0.iter().any(look)
    }

    /// Keeps the members `keep` says to; `keep` only looks.
    pub fn retain(&mut self, keep: impl Fn(&T) -> bool) {
        self.0.retain(keep)
    }

    /// The members in their order.
    pub fn sorted(&self) -> std::vec::IntoIter<&T>
    where
        T: Ord,
    {
        let mut v: Vec<&T> = self.0.iter().collect();
        v.sort_unstable();
        v.into_iter()
    }

    /// The members themselves, in their order.
    pub fn into_sorted(self) -> std::vec::IntoIter<T>
    where
        T: Ord,
    {
        let mut v: Vec<T> = self.0.into_iter().collect();
        v.sort_unstable();
        v.into_iter()
    }
}

impl<T: Eq + Hash, S: BuildHasher> Set<T, S> {
    pub fn contains<Q: ?Sized + Eq + Hash>(&self, t: &Q) -> bool
    where
        T: Borrow<Q>,
    {
        self.0.contains(t)
    }

    /// Whether `t` was new.
    pub fn insert(&mut self, t: T) -> bool {
        self.0.insert(t)
    }

    /// Whether `t` was there.
    pub fn remove<Q: ?Sized + Eq + Hash>(&mut self, t: &Q) -> bool
    where
        T: Borrow<Q>,
    {
        self.0.remove(t)
    }

    pub fn is_disjoint(&self, other: &Self) -> bool {
        self.0.is_disjoint(&other.0)
    }

    /// Takes in every member of `other`.
    pub fn absorb(&mut self, other: Set<T, S>) {
        self.0.extend(other.0)
    }

    /// Takes in a copy of every member of `other`.
    pub fn absorb_copies(&mut self, other: &Set<T, S>)
    where
        T: Clone,
    {
        self.0.extend(other.0.iter().cloned())
    }

    /// A copy of the members `keep` says to; `keep` only looks.
    pub fn filtered(&self, keep: impl Fn(&T) -> bool) -> Set<T, S>
    where
        T: Clone,
        S: Default,
    {
        Set(self.0.iter().filter(|t| keep(t)).cloned().collect())
    }
}

impl<T: Eq + Hash, S: BuildHasher + Default> FromIterator<T> for Set<T, S> {
    fn from_iter<I: IntoIterator<Item = T>>(members: I) -> Self {
        Set(members.into_iter().collect())
    }
}

impl<T: Eq + Hash, S: BuildHasher> Extend<T> for Set<T, S> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, members: I) {
        self.0.extend(members)
    }
}

impl<T: Eq + Hash, S: BuildHasher> PartialEq for Set<T, S> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl<T: Eq + Hash, S: BuildHasher> Eq for Set<T, S> {}

/// In the members' order (as [`Map`]'s).
impl<T: Ord + fmt::Debug, S> fmt::Debug for Set<T, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.sorted()).finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Two tables with the same entries and other histories: put in the other way round, and one
    /// grown large and emptied first, so that its table is laid out otherwise.
    fn two_histories() -> (Map<u32, u32>, Map<u32, u32>) {
        let a: Map<u32, u32> = (0..100).map(|k| (k * 7919, k)).collect();
        let mut b: Map<u32, u32> = (0..10_000).map(|k| (k, k)).collect();
        b.clear();
        b.extend((0..100).rev().map(|k| (k * 7919, k)));
        (a, b)
    }

    #[test]
    fn what_a_map_answers_does_not_follow_its_table() {
        let (a, b) = two_histories();
        // (the premise: std walks the two in different orders)
        let walk = |m: &Map<u32, u32>| m.0.keys().copied().collect::<Vec<_>>();
        assert_ne!(walk(&a), walk(&b));
        assert_eq!(a, b);
        assert_eq!(format!("{a:?}"), format!("{b:?}"));
        assert!(a.sorted().eq(b.sorted()));
        assert!(a.sorted().is_sorted_by_key(|(k, _)| *k));
        // by a rank that tells them apart, and by one that does not: then by the key
        fn values_by(m: &Map<u32, u32>, rank: impl Fn(u32) -> u32) -> Vec<u32> {
            m.sorted_by_key(|_, v| rank(*v)).map(|e| *e.1).collect()
        }
        let back = |m| values_by(m, |v| u32::MAX - v);
        assert_eq!(back(&a), (0..100).rev().collect::<Vec<u32>>());
        assert_eq!(back(&a), back(&b));
        let tens = |m| values_by(m, |v| v % 10);
        let expected: Vec<u32> = (0..10)
            .flat_map(|r| (0..10).map(move |t| t * 10 + r))
            .collect();
        assert_eq!((tens(&a), tens(&b)), (expected.clone(), expected));
        assert_eq!(a.least(|_, v| v % 10 == 3), Some((&(3 * 7919), &3)));
        assert_eq!(a.least(|_, v| v % 10 == 3), b.least(|_, v| v % 10 == 3));
        assert_eq!(
            (a.sum(|_, v| *v as usize), b.sum(|_, v| *v as usize)),
            (4950, 4950)
        );
        for m in [&a, &b] {
            assert!(m.any(|_, v| *v == 99) && !m.any(|_, v| *v == 100));
        }
        let doubled = |m: Map<u32, u32>| m.map_values(|k, v| k + v * 2);
        let expected = (0..100).map(|k| (k * 7919, k * 7919 + k * 2));
        assert!(doubled(a.clone()).into_sorted().eq(expected));
        assert_eq!(doubled(a.clone()), doubled(b.clone()));
        // under other keys: some dropped; and of two sent to one key, the later in the old order
        let evens = |m: Map<u32, u32>| m.rekeyed(|k| (k % 2 == 0).then_some(k / 7919));
        assert!(
            evens(a.clone())
                .into_sorted()
                .eq((0..50).map(|k| (k * 2, k * 2)))
        );
        let pairs = |m: Map<u32, u32>| m.rekeyed(|k| Some(k / 7919 / 2));
        assert!(
            pairs(a.clone())
                .into_sorted()
                .eq((0..50).map(|k| (k, k * 2 + 1)))
        );
        assert_eq!(pairs(a), pairs(b));
    }

    #[test]
    fn what_a_set_answers_does_not_follow_its_table() {
        let a: Set<u32> = (0..100).map(|k| k * 7919).collect();
        let mut b: Set<u32> = (0..10_000).collect();
        b.clear();
        b.extend((0..100).rev().map(|k| k * 7919));
        let walk = |s: &Set<u32>| s.0.iter().copied().collect::<Vec<_>>();
        assert_ne!(walk(&a), walk(&b));
        assert_eq!(a, b);
        assert_eq!(format!("{a:?}"), format!("{b:?}"));
        assert!(a.sorted().eq(b.sorted()) && a.sorted().is_sorted());
        assert_eq!(a.filtered(|k| k % 2 == 0), b.filtered(|k| k % 2 == 0));
        let small = a.filtered(|k| *k < 3 * 7919);
        assert!(small.into_sorted().eq([0, 7919, 2 * 7919]));
        assert!(a.any(|k| *k == 7919) && !a.any(|k| *k == 1));
        assert!(a.into_sorted().eq(b.into_sorted()));
    }

    /// Two seeded tables have two seeds, so `std` walks them in different orders though they were
    /// filled alike; they answer alike.
    #[test]
    fn what_a_seeded_table_answers_does_not_follow_its_seed() {
        let fill = || {
            (0..100)
                .map(|k| (format!("n{k}"), k))
                .collect::<TextMap<String, u32>>()
        };
        let (a, b) = (fill(), fill());
        let walk = |m: &TextMap<String, u32>| m.0.values().copied().collect::<Vec<_>>();
        assert_ne!(walk(&a), walk(&b));
        assert_eq!(a, b);
        assert_eq!(format!("{a:?}"), format!("{b:?}"));
        assert!(a.sorted().eq(b.sorted()));
        assert_eq!(a.least(|_, v| v % 7 == 3), b.least(|_, v| v % 7 == 3));
        assert_eq!(a.sum(|_, v| *v as usize), b.sum(|_, v| *v as usize));
        let names =
            |m: &TextMap<String, u32>| m.sorted().map(|e| e.0.clone()).collect::<TextSet<_>>();
        assert_eq!(
            names(&a).filtered(|n| n.len() == 2),
            names(&b).filtered(|n| n.len() == 2)
        );
        assert!(
            a.map_values(|_, v| v + 1)
                .into_sorted()
                .eq(b.map_values(|_, v| v + 1).into_sorted())
        );
    }

    #[test]
    fn edits_of_the_whole_table() {
        let mut m: Map<u32, u32> = (0..10).map(|k| (k, k)).collect();
        m.retain(|k, v| {
            *v += 1;
            k % 2 == 0
        });
        m.for_each_value_mut(|_, v| *v *= 10);
        let expected = (0..5).map(|k| (k * 2, (k * 2 + 1) * 10));
        assert!(m.sorted().map(|(k, v)| (*k, *v)).eq(expected));
        // where both have a key, the one taken in stands
        m.absorb([(0, 0), (1, 1)].into_iter().collect());
        assert_eq!((m[&0], m[&1], m[&2], m.len()), (0, 1, 30, 6));
        let set = |members: &[u32]| members.iter().copied().collect::<Set<u32>>();
        let mut s = set(&[1, 2, 3]);
        s.absorb_copies(&set(&[3, 4]));
        s.absorb(set(&[5]));
        s.retain(|t| *t != 2);
        assert!(s.remove(&1) && !s.remove(&1));
        assert!(s.sorted().copied().eq([3, 4, 5]));
        assert!(set(&[2, 6]).is_disjoint(&s) && !set(&[2, 5]).is_disjoint(&s));
    }
}
