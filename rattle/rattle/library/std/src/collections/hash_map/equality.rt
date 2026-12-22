// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A map's `==`. It takes two passes unless the tables are known to be right.

use super::RawMap;
use crate::vec::Vec;
use core::hash::{BuildHasher, Hash, hash_with};

/// Finds each of `part`'s entries in `whole`, and marks where.
pub(super) fn match_each<K: Hash, V: PartialEq, S: BuildHasher>(
    whole: &RawMap<K, V>,
    part: &RawMap<K, V>,
    hasher: &S,
) -> Option<Vec<bool>>
    ensures {
        elim result [
            | None ↦ specs.hashed.includes K-PartialEq.eq V-PartialEq.eq
                (specs.raw.entries whole.now) (specs.raw.entries part.now) ≡ false
            | Some marks ↦
                (specs.hashed.includes K-PartialEq.eq V-PartialEq.eq
                    (specs.raw.entries whole.now) (specs.raw.entries part.now) ≡ true)
                × specs.hash_layout.Marks K-PartialEq.eq V-PartialEq.eq part.now whole.now marks
        ]
    }
{
    let count = part.slot_count();
    let mut marks = unmarked(whole.slot_count());

    let mut slot = 0;
    while slot < count {
        if let Some(entry) = part.at(slot) {
            let found = locate(whole, entry, hasher)?;
            mark(marks.as_mut_slice(), found);
        }
        slot += 1;
    }
    Some(marks)
}

pub(super) fn has_the_rest<K: Hash, V: PartialEq, S: BuildHasher>(
    whole: &RawMap<K, V>,
    part: &RawMap<K, V>,
    marks: &[bool],
    hasher: &S,
) -> bool
    requires { specs.hash_layout.Marks K-PartialEq.eq V-PartialEq.eq whole.now part.now marks.now }
    ensures {
        result ≡ specs.hashed.includes K-PartialEq.eq V-PartialEq.eq
            (specs.raw.entries whole.now) (specs.raw.entries part.now)
    }
{
    let count = part.slot_count();
    let mut slot = 0;
    while slot < count {
        if let Some(entry) = part.at(slot) && !is_marked(marks, slot) && !has_entry(whole, entry, hasher) {
            return false;
        }
        slot += 1;
    }
    true
}

fn unmarked(count: usize) -> Vec<bool>
    ensures { (i : ℕ) → specs.vec.get_elem? result i ≢ Some true }
{
    let mut marks = Vec::with_capacity(count);
    let mut index = 0;
    while index < count {
        marks.push(false);
        index += 1;
    }
    marks
}

fn mark(marks: &mut [bool], slot: usize)
    ensures { (i : ℕ) → i ≢ slot → specs.vec.get_elem? marks.new i ≡ specs.vec.get_elem? marks.old i }
{
    if slot >= marks.len() {
        return;
    }
    marks[slot] = true;
}

fn is_marked(marks: &[bool], slot: usize) -> bool
    ensures { result ≡ true → specs.vec.get_elem? marks.now slot ≡ Some true }
{
    slot < marks.len() && marks[slot]
}

fn has_entry<K: Hash, V: PartialEq, S: BuildHasher>(
    map: &RawMap<K, V>,
    entry: &(K, V),
    hasher: &S,
) -> bool
    ensures { result ≡ specs.hashed.is_entry K-PartialEq.eq V-PartialEq.eq entry.now (specs.raw.entries map.now) }
{
    let Some(_) = locate(map, entry, hasher) else {
        return false;
    };
    true
}

fn locate<K: Hash, V: PartialEq, S: BuildHasher>(
    map: &RawMap<K, V>,
    entry: &(K, V),
    hasher: &S,
) -> Option<usize>
    ensures {
        elim result [
            | None ↦ specs.hashed.is_entry K-PartialEq.eq V-PartialEq.eq entry.now (specs.raw.entries map.now) ≡ false
            | Some slot ↦ specs.hash_layout.is_at K-PartialEq.eq V-PartialEq.eq entry.now map.now.slots slot ≡ true
        ]
    }
{
    let count = map.slot_count();
    let key = &entry.0;
    let guess = map.find::<_, S>(hash_with(hasher, key), key).unwrap_or(count);
    if is_at(entry, map, guess) {
        return Some(guess);
    }

    let mut slot = 0;
    while slot < count {
        if slot != guess && is_at(entry, map, slot) {
            return Some(slot);
        }
        slot += 1;
    }
    None
}

fn is_at<K: PartialEq, V: PartialEq>(entry: &(K, V), map: &RawMap<K, V>, slot: usize) -> bool
    ensures { result ≡ specs.hash_layout.is_at K-PartialEq.eq V-PartialEq.eq entry.now map.now.slots slot }
{
    match map.at(slot) {
        Some(own) => K::eq(&entry.0, &own.0) && V::eq(&entry.1, &own.1),
        None => false,
    }
}

impl<K: Hash + Eq, V: PartialEq> RawMap<K, V> {
    /// Each map's keys are distinct, so if the sizes agree it needs only one direction.
    pub(super) fn equals_valid<S: BuildHasher>(&self, other: &RawMap<K, V>, hasher: &S) -> bool
        requires own { specs.raw.IsValid K-PartialEq.eq (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) self.now }
        requires other {
            specs.raw.IsValid K-PartialEq.eq (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) other.now
        }
        ensures {
            result ≡ specs.hashed.map_eq K-PartialEq.eq V-PartialEq.eq
                (specs.raw.entries self.now) (specs.raw.entries other.now)
        }
    {
        if self.len() != other.len() {
            return false;
        }

        let count = self.slot_count();
        let mut slot = 0;
        while slot < count {
            if !other.covers(self.at(slot), hasher) {
                return false;
            }
            slot += 1;
        }
        true
    }

    #[inline]
    fn covers<S: BuildHasher>(&self, slot: Option<&(K, V)>, hasher: &S) -> bool
        requires { specs.raw.IsValid K-PartialEq.eq (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) self.now }
        ensures {
            result ≡ specs.hashed.includes K-PartialEq.eq V-PartialEq.eq (specs.raw.entries self.now)
                (specs.slot.contents [ specs.hashed.referent slot ])
        }
    {
        let Some(entry) = slot else { return true };
        let Some(value) = self.get(&entry.0, hasher) else { return false };
        V::eq(&entry.1, value)
    }
}
