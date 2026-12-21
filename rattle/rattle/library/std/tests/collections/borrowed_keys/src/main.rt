// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The status follows only from the maps' contracts, through each kind of reference.

use core::cmp::Ordering;
use std::borrow::{Borrow, Like, Reference};
use std::collections::{BTreeMap, HashKey, HashMap, HashQuery, OrdKey, OrdQuery};

#[derive(Drop, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Name {
    first: String,
    last: String,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct FullName<'a> {
    first: &'a str,
    last: &'a str,
}

impl<'a, 'q> Like<FullName<'q>> for FullName<'a> {
    ghost longer = { λ it. record { first = it.first; last = it.last } };
}

impl<'q> Reference for FullName<'q> {
    type At<'a> = FullName<'a> where Self: 'a;

    fn shorten<'a>(self) -> FullName<'a> where Self: 'a {
        self
    }
}

impl<'q> HashQuery for FullName<'q> {
    fn eq_at<'a>(self, other: FullName<'a>) -> bool where Self: 'a {
        let short: FullName<'a> = self;
        short == other
    }
}

impl<'q> Borrow<FullName<'q>> for Name {
    ghost borrowed = { λ it. record { first = record { now = it.first }; last = record { now = it.last } } };

    fn borrow<'a>(&'a self) -> FullName<'a> where FullName<'q>: 'a {
        FullName { first: self.first.as_str(), last: self.last.as_str() }
    }
}

impl<'q> HashKey<FullName<'q>> for Name {
    ghost keeps_eq = { λ _ _. refl };
    ghost keeps_hash = { λ _ _. refl };
}

impl<'q> OrdQuery for FullName<'q> {
    fn cmp_at<'a>(self, other: FullName<'a>) -> Ordering where Self: 'a {
        let short: FullName<'a> = self;
        short.cmp(&other)
    }
}

impl<'q> OrdKey<FullName<'q>> for Name {
    ghost keeps_cmp = { λ _ _. refl };
}

fn hashed<K: HashKey<Q> + Drop, Q: HashQuery>(owned: K, query: Q) -> u8
    ensures { K-Borrow.borrowed owned ≡ query → result ≡ 7 }
{
    let mut map = HashMap::new();
    map.insert(owned, 7u8);
    let Some(found) = map.get(query) else { return 0 };
    *found
}

fn ordered<K: OrdKey<Q> + Drop, Q: OrdQuery>(owned: K, query: Q) -> u8
    ensures { K-Borrow.borrowed owned ≡ query → result ≡ 7 }
{
    let mut map = BTreeMap::new();
    map.insert(owned, 7u8);
    let Some(found) = map.get(query) else { return 0 };
    *found
}

fn bytes() -> Vec<u8>
    ensures { result ≡ [ 1 ] }
{
    let mut all = Vec::new();
    all.push(1);
    all
}

fn main() -> u8
    ensures { result ≡ 42 }
{
    let (text, list) = (String::new(), bytes());
    let (word, slice) = (text.as_str(), list.as_slice());
    let full = FullName { first: word, last: word };

    let by_text = hashed(String::new(), word) + ordered(String::new(), word);
    let by_slice = hashed(bytes(), slice) + ordered(bytes(), slice);
    let by_name = hashed(Name { first: String::new(), last: String::new() }, full)
        + ordered(Name { first: String::new(), last: String::new() }, full);
    by_text + by_slice + by_name
}
