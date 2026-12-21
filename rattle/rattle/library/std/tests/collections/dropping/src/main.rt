// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A collection's drop goes by the elements that it has.

#![total]

mod tree;

use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet, LinkedList, VecDeque};
use std::hash::Hash;

/// A `T`'s drop may do anything, but none is left to drop.
fn gather<T: Drop>(vector: Vec<T>, queue: VecDeque<T>, list: LinkedList<T>) -> Vec<T>
    panics_only_if { ⊥ }
{
    let mut all = Vec::new();
    'vector: for item in vector {
        all.push(item);
    }
    'queue: for item in queue {
        all.push(item);
    }
    'list: for item in list {
        all.push(item);
    }
    all
}

fn drop_sequences<T: Drop + Ord>(queue: VecDeque<T>, list: LinkedList<T>, heap: BinaryHeap<T>)
    requires { (queue ≡ []) × (list ≡ []) × (heap ≡ []) }
    total_if { ⊤ }
    panics_only_if { ⊥ }
{}

fn drop_ordered<K: Drop + Ord, V: Drop>(map: BTreeMap<K, V>, keys: BTreeSet<K>)
    requires { (map ≡ []) × (keys ≡ []) }
    total_if { ⊤ }
    panics_only_if { ⊥ }
{}

fn drop_hashed<K: Drop + Hash, V: Drop>(map: HashMap<K, V>, keys: HashSet<K>)
    requires { specs.IsEmptyMap map × specs.IsEmptyMap keys }
    total_if { ⊤ }
    panics_only_if { ⊥ }
{}

/// Dropping a `&mut` shows that it ends as it is.
fn lend(first: &mut u8, second: &mut u8)
    ensures first { first.new ≡ first.old }
    ensures second { second.new ≡ second.old }
{
    let mut vector = Vec::new();
    vector.push(Some(first));

    let mut queue = VecDeque::new();
    queue.push_back(second);
}

/// No drop compares or hashes a key.
fn outlive_keys() {
    let (mut ordered, mut hashed) = (BTreeSet::new(), HashSet::new());
    let key = 1u8;
    ordered.insert(&key);
    hashed.insert(&key);
}

struct Linear;

fn main() -> u8 {
    drop_sequences::<u8>(VecDeque::new(), LinkedList::new(), BinaryHeap::new());
    drop_ordered::<u8, u8>(BTreeMap::new(), BTreeSet::new());
    drop_hashed::<u8, u8>(HashMap::new(), HashSet::new());
    BTreeMap::<u8, Linear>::new().destroy_empty();
    outlive_keys();
    let _all = gather(vec![1u8], VecDeque::new(), LinkedList::new());
    let _tree = tree::Tree::around(tree::Tree::leaf());

    let (mut first, mut second) = (3, 4);
    lend(&mut first, &mut second);
    first + second
}
