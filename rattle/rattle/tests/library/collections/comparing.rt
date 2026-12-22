// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, LinkedList};

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
struct Table {
    rows: BTreeMap<String, u32>,
}

fn subset(bits: u32) -> BTreeSet<u32> {
    (0..3).filter(|bit| bits >> *bit & 1 == 1).collect()
}

fn comparisons() {
    for one in 0..8 {
        for other in 0..8 {
            let (ours, theirs) = (subset(one), subset(other));
            let forward: HashSet<u32> = ours.iter().copied().collect();
            let backward: HashSet<u32> = theirs.iter().rev().copied().collect();
            print!("{:?} {} {}, ", ours.cmp(&theirs), ours == theirs, forward == backward);
        }
        println!("{:?}", subset(one));
    }

    // These have the same entries in different blocks.
    let rising: BTreeMap<u32, f64> = (0..300).map(|key| (key, 1.0)).collect();
    let mut falling: BTreeMap<u32, f64> = (0..300).rev().map(|key| (key, 1.0)).collect();
    for value in [1.0, 2.0, 0.0, f64::NAN] {
        falling.insert(250, value);
        println!("{} {:?}", rising == falling, rising.partial_cmp(&falling));
    }

    let mut sets: HashSet<BTreeSet<u32>> = (0..20).map(|bits| subset(bits)).collect();
    sets.insert((0..300).collect());
    sets.insert((0..300).rev().collect());
    println!("{}", sets.len());

    let mut table = Table { rows: BTreeMap::new() };
    table.rows.insert(String::from("a"), 1);
    println!("{}", table > Table { rows: BTreeMap::new() });

    let (short, long): (LinkedList<u32>, LinkedList<u32>) = ((0..2).collect(), (0..3).collect());
    println!("{} {}", short == long, short < long);
}

fn queries(name: &str) {
    let (mut hashed, mut ordered): (HashMap<&str, u8>, BTreeMap<&str, u8>) = Default::default();
    hashed.insert("a", 1);
    ordered.insert("a", 2);
    println!("{:?} {:?} {:?}", hashed.get(name), ordered.get(name), hashed.get(&name));

    let (mut hashed, mut ordered): (HashSet<Vec<u8>>, BTreeSet<Vec<u8>>) = Default::default();
    hashed.insert(vec![b'a']);
    ordered.insert(vec![b'a']);
    println!("{} {}", hashed.contains(name.as_bytes()), ordered.contains(name.as_bytes()));

    let (mut hashed, mut ordered): (HashSet<&[u8]>, BTreeSet<&[u8]>) = Default::default();
    hashed.insert("a".as_bytes());
    ordered.insert("a".as_bytes());
    println!("{} {}", hashed.remove(name.as_bytes()), ordered.remove(name.as_bytes()));
}

fn main() {
    comparisons();
    queries("a");
    queries("ab");
}
