// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::slot::{self, Slot, Slots};

fn main() {
    let mut words = Vec::with_capacity(6);
    words.extend(["a", "b", "c"].map(|word| word.to_string()));
    let mut slots = Slots::from_vec(words);

    // Up over themselves, and then one down past another.
    slot::move_within(slots.as_mut_slice(), 0, 2, 3);
    slot::move_within(slots.as_mut_slice(), 4, 1, 1);
    slots.put(0, "d".to_string());
    slots.at_mut(2).push('!');
    println!("{} {:?}", slots.capacity(), slot::values(&slots.as_slice()[..4]));

    let mut other = Slots::try_with_capacity(4).unwrap();
    slot::move_from(other.as_mut_slice(), &mut slots.as_mut_slice()[..4]);
    slot::values_mut(other.as_mut_slice()).reverse();
    other.as_mut_slice()[3].clear();
    println!("{} {}", other.take(2), other.at(0));

    let mut words = other.into_vec(2);
    slot::with_slots(&mut words, |both: &mut [Slot<String>]| {
        let first = both[0].take();
        slot::move_within(both, 1, 0, 1);
        both[1].put(first);
    });
    println!("{words:?} {}", words.capacity());
    println!("{} {}", size_of::<Slot<u16>>(), size_of::<Slots<u16>>());
}
