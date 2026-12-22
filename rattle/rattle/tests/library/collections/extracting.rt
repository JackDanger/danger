// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::collections::{BTreeMap, BTreeSet, LinkedList};
use std::ops::Bound::{Excluded, Included, Unbounded};

fn lists() {
    let mut list: LinkedList<u32> = (1..=9).collect();
    let evens: Vec<u32> = list.extract_if(|x| *x % 2 == 0).collect();
    println!("{evens:?} {list:?}");

    let mut some = list.extract_if(|x| {
        *x += 10;
        *x > 12
    });
    println!("{:?} {:?}", some.next(), some.size_hint());
    drop(some);
    println!("{list:?} {}", list.len());
    println!("{:?}", LinkedList::<u8>::new().extract_if(|_| true).next());
}

fn maps() {
    for (size, step) in [(0, 1), (5, 2), (300, 1), (300, 7), (5000, 3), (5000, 1000)] {
        let mut map: BTreeMap<u32, u32> = (0..size).map(|key| (key, key * 2)).collect();
        let taken: Vec<(u32, u32)> = map.extract_if(size / 10..=size / 2, |key, value| {
            *value += 1;
            key % step == 0
        }).collect();
        let sum = |pairs: &mut dyn Iterator<Item = (u32, u32)>| pairs.fold(0u64, |all, (k, v)| all * 31 % 1000003 + k as u64 + 7 * v as u64);
        println!("{} {} {} {}", taken.len(), map.len(), sum(&mut taken.into_iter()), sum(&mut map.into_iter()));
    }

    let mut map: BTreeMap<u32, &str> = [(1, "a"), (2, "b"), (3, "c"), (4, "d")].into();
    println!("{:?}", map.extract_if((Excluded(1), Unbounded), |_, _| true).next());
    println!("{:?}", map.extract_if((Included(4), Excluded(2)), |_, _| true).next());
    println!("{:?}", map.extract_if((Excluded(3), Excluded(3)), |_, _| true).next());
    println!("{:?} {map:?}", map.extract_if(.., |key, _| *key != 3).collect::<Vec<_>>());

    let mut many: BTreeMap<u32, ()> = (0..3000).map(|key| (key, ())).collect();
    println!("{:?}", many.extract_if(5..9, |_, _| true).size_hint());
    while many.extract_if(.., |_, _| true).next().is_some() {}

    let mut set: BTreeSet<u32> = (0..100).collect();
    println!("{:?} {}", set.extract_if(90.., |key| key % 3 == 0).collect::<Vec<_>>(), set.len());
}

fn main() {
    lists();
    maps();
}
