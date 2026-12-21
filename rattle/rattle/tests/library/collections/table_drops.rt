// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

// A map's slots don't drop their entries, so each way out of the map has to.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

fn filled(owner: &Rc<u8>) -> HashMap<u32, (u32, Rc<u8>)> {
    let mut map = HashMap::new();
    for key in 0..40 {
        map.insert(key, (key, Rc::clone(owner)));
    }
    map
}

fn main() {
    let owner = Rc::new(0);
    let say = |step: &str| println!("{step}: {}", Rc::strong_count(&owner) - 1);

    let mut map = filled(&owner);
    let copy = map.clone();
    say("clone");
    drop(copy);
    say("drop");

    let values: Vec<_> = map.iter_mut().collect();
    for (key, value) in values {
        value.0 += *key;
    }
    map.retain(|_, value| value.0 < 60);
    say("retain");

    let mut rest = map.clone().into_iter();
    rest.next();
    println!("{} to come", rest.len());
    drop(rest);
    say("into_iter");

    map.clear();
    say("clear");
    map.insert(1, (1, Rc::clone(&owner)));
    say("reuse");
    map.drain();
    say("drain");

    let units: HashSet<()> = [(), ()].into_iter().collect();
    println!("{}", units.clone().into_iter().count());
}
