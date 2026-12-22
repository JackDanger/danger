// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tree's hash starts with its length, so an item can't pass for one of the next tree's.

use std::collections::BTreeSet;
use std::hash::{DefaultHasher, Hash, Hasher};

fn hash(first: &BTreeSet<u64>, second: &BTreeSet<u64>) -> u64 {
    let mut hasher = DefaultHasher::new();
    first.hash(&mut hasher);
    second.hash(&mut hasher);
    hasher.finish()
}

#[unconfined]
fn main() {
    let (empty, mut zero) = (BTreeSet::new(), BTreeSet::new());
    zero.insert(0);
    println!("{}", hash(&zero, &empty) == hash(&empty, &zero));
}
