// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::boxed::{BoxSlice, BoxStr};
use std::collections::{BTreeSet, HashSet};

#[derive(Clone, Debug, PartialEq, PartialOrd)]
struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("dropped {}", self.0);
    }
}

fn main() {
    println!("{} {}", size_of::<Option<BoxSlice<u64>>>(), size_of::<Option<BoxStr>>());

    let mut roomy = Vec::with_capacity(9);
    roomy.extend([Loud(1), Loud(2)]);
    let mut boxed = roomy.into_boxed_slice();
    let copy = boxed.clone();
    boxed[1] = Loud(3);
    println!("{boxed:?} {} {}", boxed == copy, boxed > copy);
    println!("{}", boxed.into_vec().capacity());

    let units: BoxSlice<()> = (0..5).map(|_| ()).collect();
    let empty: BoxSlice<Loud> = Vec::with_capacity(3).into_boxed_slice();
    println!("{} {}", units.len(), empty.len());

    let text: BoxStr = "héllo".into();
    let hashed = HashSet::from([text.clone()]);
    let ordered = BTreeSet::from([text.clone()]);
    println!("{} {} {}", hashed.contains("héllo"), ordered.contains("hello"), text.into_string());
}
