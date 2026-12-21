// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::list::List;
use crate::random::mix;
use core::mem::replace;

pub trait Key {
    fn hash(&self) -> u64;
    fn is_same(&self, other: &Self) -> bool;
}

impl Key for u32 {
    fn hash(&self) -> u64 {
        mix(*self as u64)
    }

    fn is_same(&self, other: &u32) -> bool {
        *self == *other
    }
}

impl Key for u64 {
    fn hash(&self) -> u64 {
        mix(*self)
    }

    fn is_same(&self, other: &u64) -> bool {
        *self == *other
    }
}

impl Key for List<u8> {
    fn hash(&self) -> u64 {
        self.fold(7, |sum: u64, byte: &u8| mix(sum ^ *byte as u64))
    }

    fn is_same(&self, other: &List<u8>) -> bool {
        if self.len() != other.len() {
            return false;
        }
        let mut index = 0;
        while index < self.len() {
            if self.get(index) != other.get(index) {
                return false;
            }
            index += 1;
        }
        true
    }
}

#[derive(Drop)]
struct Entry<K, V> {
    key: K,
    value: V,
}

/// Open addressing. Nothing is removed.
#[derive(Drop)]
pub struct Map<K, V> {
    slots: List<Option<Entry<K, V>>>,
    len: usize,
}

fn empty_slots<K, V>(count: usize) -> List<Option<Entry<K, V>>> {
    let mut slots = List::new();
    while slots.len() < count {
        slots.push(None);
    }
    slots
}

impl<K: Key + Drop, V: Drop> Map<K, V> {
    pub fn new() -> Map<K, V> {
        Map { slots: empty_slots(8), len: 0 }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    /// The key's slot, or the empty one where it would go.
    fn slot_of(&self, key: &K) -> usize {
        let mask = self.slots.len() - 1;
        let mut index = key.hash() as usize & mask;
        loop {
            match self.slots.at(index) {
                Some(entry) => {
                    if entry.key.is_same(key) {
                        return index;
                    }
                }
                None => return index,
            }
            index = (index + 1) & mask;
        }
    }

    pub fn get(&self, key: &K) -> Option<&V> {
        match self.slots.at(self.slot_of(key)) {
            Some(entry) => Some(&entry.value),
            None => None,
        }
    }

    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        let index = self.slot_of(key);
        match self.slots.at_mut(index) {
            Some(entry) => Some(&mut entry.value),
            None => None,
        }
    }

    pub fn insert(&mut self, key: K, value: V) {
        if 4 * (self.len + 1) > 3 * self.slots.len() {
            self.grow();
        }
        let index = self.slot_of(&key);
        let old = replace(self.slots.at_mut(index), Some(Entry { key, value }));
        if !old.is_some() {
            self.len += 1;
        }
    }

    fn grow(&mut self) {
        let count = 2 * self.slots.len();
        let mut old = replace(&mut self.slots, empty_slots(count));
        while let Some(slot) = old.pop() {
            if let Some(entry) = slot {
                let index = self.slot_of(&entry.key);
                *self.slots.at_mut(index) = Some(entry);
            }
        }
    }

    /// In no particular order.
    pub fn each<F: FnMut(&K, &V) + Drop>(&self, mut visit: F) {
        let mut index = 0;
        while index < self.slots.len() {
            if let Some(entry) = self.slots.at(index) {
                visit(&entry.key, &entry.value);
            }
            index += 1;
        }
    }
}
