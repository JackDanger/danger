// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lending several values at once.

use crate::collections::{HashKey, HashQuery};
use super::RawMap;
use super::lent::Lent;
use core::array::from_fn;
use core::hash::{BuildHasher, hash_with};

impl<K, V> RawMap<K, V> {
    /// It panics if two keys lead to one entry.
    pub(crate) fn get_disjoint_mut<Q, S, const N: usize>(&mut self, keys: [Q; N], hasher: &S) -> [Option<&mut V>; N]
    where
        Q: HashQuery,
        S: BuildHasher,
        K: HashKey<Q>,
        ensures lends {
            specs.raw.IsValid K-PartialEq.eq (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) self.old
            → specs.visiting.LendsEach (specs.against Q-PartialEq.eq K-Borrow.borrowed) keys
                (specs.raw.borrowed self) result
        }
        ensures keeps { specs.raw.KeepsKeys self.old self.new }
        panics_only_if {
            specs.visiting.Overlap (specs.against Q-PartialEq.eq K-Borrow.borrowed) keys (specs.raw.entries self.old)
            ⊎ bounds-panic
        }
    {
        let mut slots = [None; N];
        let mut index = 0;
        while index < N {
            let key = keys[index];
            slots[index] = self.find::<_, S>(hash_with(hasher, &key), key);
            index += 1;
        }
        self.values_at(slots)
    }

    #[partial]
    pub(crate) fn get_disjoint_mut_by<Q, H, F, const N: usize>(
        &mut self,
        keys: [Q; N],
        hash_of: H,
        is_equal: F,
    ) -> [Option<&mut V>; N]
    where
        Q: Drop,
        H: Fn(&Q) -> u64 + Unconditional + Drop,
        F: Fn(&Q, &K) -> bool + Unconditional + Drop,
    {
        let mut slots = [None; N];
        let mut index = 0;
        while index < N {
            let key = &keys[index];
            slots[index] = self.find_by(hash_of(key), |own: &K| is_equal(key, own));
            index += 1;
        }
        self.values_at(slots)
    }

    fn values_at<const N: usize>(&mut self, slots: [Option<usize>; N]) -> [Option<&mut V>; N]
        requires { specs.hash_slots.ArePicked (specs.table.is_used self.old.table) slots }
        ensures keeps { specs.hash_layout.SameKeys self.old self.new }
        ensures each {
            (index : ℕ) (slot : Option ℕ) (value : _)
            → specs.slot.get_elem? slots index ≡ Some slot
            → specs.slot.get_elem? result index ≡ Some value
            → specs.hash_slots.IsLoanAt self.old.slots self.new.slots slot value
        }
        ensures others {
            (slot : ℕ) → specs.hash_slots.IsNotAmong slots N slot
            → specs.slot.get_elem? self.new.slots slot ≡ specs.slot.get_elem? self.old.slots slot
        }
        panics_only_if { specs.hash_slots.Repeats slots }
    {
        let mut entries = Lent::new(self.slots.as_mut_slice());
        let mut values: [Option<&mut V>; N] = from_fn(|_| None);
        let mut index = 0;
        while index < N {
            if let Some(slot) = slots[index] {
                if is_among(&slots, index, slot) {
                    core::panicking::abort("duplicate keys found");
                }
                values[index] = Some(entries.take(slot).1);
            }
            index += 1;
        }
        values
    }
}

fn is_among(slots: &[Option<usize>], count: usize, slot: usize) -> bool
    requires { count ≤ length slots.now }
    ensures { result ≡ false → specs.hash_slots.IsNotAmong slots.now count slot }
    ensures found { result ≡ true → specs.hash_slots.IsAmong slots.now count slot }
{
    let mut index = 0;
    while index < count {
        if let Some(other) = slots[index]
            && other == slot
        {
            return true;
        }
        index += 1;
    }
    false
}
