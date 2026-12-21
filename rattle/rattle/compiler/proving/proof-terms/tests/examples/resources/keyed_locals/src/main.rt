// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Thread locals whose type's name keeps another crate's hidden invariant.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};

std::thread_local! {
    static HASHED: HashMap<u8, u8> = HashMap::new();
}

std::thread_local! {
    static SORTED: RefCell<BTreeMap<isize, u8>> = const { RefCell::new(BTreeMap::new()) };
}

fn main() {
    HASHED.with(|it| it.len());
    SORTED.with(|_| ());
}
