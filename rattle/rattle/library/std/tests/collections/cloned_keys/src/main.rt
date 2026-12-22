// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cloning a collection is total, and leaves no goal if each key's clone equals it.

#![total]

use std::clone::ExactClone;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet};

#[derive(Clone, Drop, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Derived {
    name: String,
    path: Vec<(u8, Option<Box<u32>>, String)>,
}

#[derive(Drop, PartialEq, Eq, PartialOrd, Ord)]
struct Written(u8);

impl Clone for Written {
    ghost is_clone = { λ original clone. clone ≡ original };
    ghost exact = { Some λ _ _ it. it };

    fn clone(&self) -> Written {
        Written(self.0)
    }
}

#[derive(Drop)]
struct Counting(u8);

/// A value's clone may differ.
impl Clone for Counting {
    fn clone(&self) -> Counting {
        Counting(self.0.wrapping_add(1))
    }
}

#[derive(Clone, Drop)]
struct Tables {
    map: BTreeMap<u32, Counting>,
    heap: BinaryHeap<Written>,
    names: HashSet<Derived>,
    nested: HashMap<BTreeSet<String>, Counting>,
}

#[derive(Clone, Drop)]
#[keyed_by(Ord)]
struct Index<K: Ord + ExactClone>(BTreeSet<K>);

fn generic<K: Ord + Clone + ExactClone>(index: &Index<K>) -> Index<K> {
    index.clone()
}

#[derive(Clone, Drop, PartialEq, Eq, PartialOrd, Ord)]
struct Tagged<K>(Vec<(K, u8)>);

fn of_parts<K: Ord + Clone + ExactClone>(set: &BTreeSet<Tagged<K>>) -> BTreeSet<Tagged<K>> {
    set.clone()
}

trait Key: Ord + Clone + ExactClone {}

#[derive(Clone, Drop, PartialEq, Eq, PartialOrd, Ord)]
struct Bounded<K: Key>(K);

impl<K: Key> Key for Bounded<K> {}

fn by_subtrait<K: Key>(set: &BTreeSet<Bounded<Bounded<K>>>) -> BTreeSet<Bounded<Bounded<K>>> {
    set.clone()
}

trait Snapshot {
    fn take<K: Ord + Clone + ExactClone, V: Clone>(&self, map: &BTreeMap<K, V>) -> BTreeMap<K, V>;
}

impl Snapshot for () {
    fn take<K: Ord + Clone + ExactClone, V: Clone>(&self, map: &BTreeMap<K, V>) -> BTreeMap<K, V> {
        map.clone()
    }
}

fn through_bound<S: Snapshot>(snapshot: &S, map: &BTreeMap<u32, Counting>) -> BTreeMap<u32, Counting> {
    snapshot.take(map)
}

fn main() -> u8 {
    let mut tables =
        Tables { map: BTreeMap::new(), heap: BinaryHeap::new(), names: HashSet::new(), nested: HashMap::new() };
    let name = Derived { name: String::new(), path: Vec::new() };
    tables.map.insert(1, Counting(7));
    tables.heap.push(Written(2));
    tables.names.insert(name.clone());

    let mut index = Index(BTreeSet::new());
    index.0.insert((3u8, true));

    let mut copy = tables.clone();
    let has_all = matches!(copy.map.get(&1), Some(Counting(8)))
        && matches!(through_bound(&(), &copy.map).get(&1), Some(Counting(9)))
        && copy.heap.pop() == Some(Written(2))
        && copy.names.contains(&name)
        && generic(&index).0.contains(&(3, true));
    if has_all { 0 } else { 1 }
}
