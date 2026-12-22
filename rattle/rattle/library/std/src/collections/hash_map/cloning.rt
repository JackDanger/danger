// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cloning a map without hashing or comparing its keys.

use super::RawMap;
use crate::collections::hash_table::Cursor;
use crate::slot::Slots;

impl<K: Clone, V: Clone> RawMap<K, V> {
    pub(super) fn duplicate(&self) -> RawMap<K, V>
        ensures keys { specs.clone.IsEquality K-Clone.is_clone → specs.raw.KeepsKeys self.now result }
        ensures copies {
            specs.clone.IsEquality K-Clone.is_clone → specs.clone.IsEquality V-Clone.is_clone
            → specs.raw.entries result ≡ specs.raw.entries self.now
        }
    {
        let count = self.slots.capacity();
        let mut slots = Slots::with_capacity(count);
        let mut cursor = Cursor::new(&self.table);
        while let Some(slot) = cursor.next(&self.table) {
            let original = self.slots.at(slot);
            let copy = original.clone();
            slots.put(slot, copy);
        }
        RawMap { table: self.table.clone(), slots }
    }
}
