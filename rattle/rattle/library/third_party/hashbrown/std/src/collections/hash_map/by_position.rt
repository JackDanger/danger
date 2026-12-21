// Modified by Anthropic, 2026-12-14

//! What a `RawMap` does with no equality or hash of its own. The dialect's map and set are built on these.

use super::RawMap;
use super::loose::{Entry, OccupiedEntry, VacantEntry};
use super::slots::key_at;
use crate::collections::hash_table::{first_lane, other_lanes, tags};

impl<K, V> RawMap<K, V> {
    /// `find`, for a key with this hash that passes a test.
    #[inline]
    pub(super) fn find_by<F: Fn(&K) -> bool + Unconditional + Drop>(&self, hash: u64, test: F) -> Option<usize>
        ensures is_used { (slot : ℕ) → result ≡ Some slot → specs.raw.IsUsed self.now slot }
        ensures found {
            (slot : ℕ) → result ≡ Some slot → (entry : K × V) × specs.raw.Finds (F-Fn.post test) self.now slot entry
        }
        ensures absent { result ≡ None → specs.raw.Misses (F-Fn.post test) self.now hash }
        ensures tries_each {
            result ≡ None
            → (slot : ℕ) (entry : K × V) → specs.raw.Holds self.now slot entry → specs.raw.Leads self.now hash slot
            → F-Fn.post test (record { now = entry.0 }) false
        }
    {
        let (windows, slots) = (self.table.windows(), self.slots.as_slice());
        if !self.table.has_slots() {
            return None;
        }
        let (mut probe, tags) = (windows.probe(hash), tags(hash));
        'homes: loop {
            let mut lanes = windows.matches(probe, tags);
            while lanes != 0 {
                let slot = probe.home + first_lane(lanes);
                if test(key_at(slots, slot)) {
                    return Some(slot);
                }
                lanes = other_lanes(lanes);
            }
            if !windows.goes_on(probe) {
                return None;
            }
            probe = windows.advance(probe);
        }
    }

    #[inline]
    pub(crate) fn get_by<F: Fn(&K) -> bool + Unconditional + Drop>(&self, hash: u64, test: F) -> Option<(&K, &V)>
        ensures {
            elim result [
                | Some it ↦ (slot : ℕ) × specs.raw.Finds (F-Fn.post test) self.now slot (it.0.now, it.1.now)
                | None ↦ specs.raw.Misses (F-Fn.post test) self.now hash
            ]
        }
    {
        let Some(slot) = self.find_by(hash, test) else { return None };
        let (key, value) = self.used(slot);
        Some((key, value))
    }

    #[inline]
    pub(crate) fn get_mut_by<F: Fn(&K) -> bool + Unconditional + Drop>(&mut self, hash: u64, test: F) -> Option<&mut V>
        ensures {
            elim result [
                | Some value ↦
                    (slot : ℕ) × (key : K) × specs.raw.Finds (F-Fn.post test) self.old slot (key, value.old)
                    × specs.raw.Writes slot (key, value.old) (key, value.new) self.old self.new
                | None ↦ specs.raw.Misses (F-Fn.post test) self.old hash × (self.new ≡ self.old)
            ]
        }
    {
        let Some(slot) = self.find_by(hash, test) else { return None };
        Some(self.at_mut(slot).1)
    }

    #[inline]
    pub(crate) fn remove_by<F: Fn(&K) -> bool + Unconditional + Drop>(&mut self, hash: u64, test: F) -> Option<(K, V)>
        ensures {
            elim result [
                | Some entry ↦
                    (slot : ℕ) × specs.raw.Finds (F-Fn.post test) self.old slot entry
                    × specs.raw.Takes slot entry self.old self.new
                | None ↦ specs.raw.Misses (F-Fn.post test) self.old hash × (self.new ≡ self.old)
            ]
        }
    {
        let Some(slot) = self.find_by(hash, test) else { return None };
        Some(self.take(slot))
    }

    #[partial]
    #[never_panics]
    pub(crate) fn entry_by<F, H>(&mut self, key: K, is_equal: F, hash_of: H) -> Entry<'_, K, V>
    where
        K: Drop,
        F: Fn(&K, &K) -> bool + Unconditional + Drop,
        H: Fn(&K) -> u64 + Unconditional + Drop,
        ensures {
            specs.raw.IsEntry (λ own. F-Fn.post is_equal (record { now = key }, own))
                (λ own. H-Fn.post hash_of (record { now = own })) key self result
        }
    {
        let hash = hash_of(&key);
        if let Some(slot) = self.find_by(hash, |own: &K| is_equal(&key, own)) {
            return Entry::Occupied(OccupiedEntry { map: self, slot });
        }
        self.reserve_by(1, hash_of);
        Entry::Vacant(VacantEntry { map: self, key, hash })
    }

    /// Stores the entry, in place of the one whose key is equal if there is one.
    #[partial]
    #[never_panics]
    pub(crate) fn replace_by<F, H>(&mut self, key: K, value: V, is_equal: F, hash_of: H) -> Option<(K, V)>
    where
        K: Drop,
        V: Drop,
        F: Fn(&K, &K) -> bool + Unconditional + Drop,
        H: Fn(&K) -> u64 + Unconditional + Drop,
        ensures {
            let gives = λ (own : specs.RefValue K). F-Fn.post is_equal (record { now = key }, own) in
            let hashes = λ (own : K). H-Fn.post hash_of (record { now = own }) in
            (slot : ℕ) × elim result [
                | Some old ↦
                    specs.raw.Finds gives self.old slot old × specs.raw.Writes slot old (key, value) self.old self.new
                | None ↦
                    (hash : ℕ) × (roomy : _) × hashes key hash × specs.raw.Misses gives self.old hash
                    × specs.raw.Rehashes hashes self.old roomy × specs.raw.Puts hash (key, value) slot roomy self.new
            ]
        }
    {
        let hash = hash_of(&key);
        if let Some(slot) = self.find_by(hash, |own: &K| is_equal(&key, own)) {
            return Some(self.exchange(slot, (key, value)));
        }
        self.reserve_by(1, hash_of);
        self.put(hash, (key, value));
        None
    }
}
