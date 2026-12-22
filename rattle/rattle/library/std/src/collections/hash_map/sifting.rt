// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Testing each of a map's entries, and removing some.

use super::RawMap;
use crate::collections::hash_table::Cursor;

impl<K, V> RawMap<K, V> {
    #[inline]
    pub(crate) fn retain<F: FnMut(&K, &mut V) -> bool + Unconditional + Drop>(
        &mut self,
        mut keep: F,
    )
    where
        K: Drop,
        V: Drop,
        ensures retains {
            specs.visiting.InAnyOrder (specs.sifting.Retains F-FnMut.post keep)
              (specs.raw.entries self.old) (specs.raw.entries self.new)
        }
        ensures hashes { specs.raw.KeepsHashes self.old self.new }
    {
        let mut cursor = Cursor::new(&self.table);
        while let Some(slot) = cursor.next(&self.table) {
            let (key, value) = self.at_mut(slot);
            if !keep(key, value) {
                self.take(slot);
            }
        }
    }

    /// Takes the next entry that passes the test. A walk starts at the slot 0.
    #[inline]
    pub(crate) fn extract<F>(&mut self, next: &mut usize, test: &mut F) -> Option<(K, V)>
    where
        F: FnMut(&K, &mut V) -> bool + Unconditional,
        ensures seeks {
            specs.visiting.Seeks F-FnMut.post (specs.raw.progress self.old next.old test.old) result
              (specs.raw.progress self.new next.new test.new)
        }
        ensures hashes { specs.raw.KeepsHashes self.old self.new }
    {
        while *next < self.slots.capacity() {
            let slot = *next;
            *next += 1;
            if self.is_used(slot) {
                let (key, value) = self.at_mut(slot);
                if (*test)(key, value) {
                    return Some(self.take(slot));
                }
            }
        }
        None
    }
}

impl<K> RawMap<K, ()> {
    #[inline]
    pub(crate) fn extract_key<F>(&mut self, next: &mut usize, test: &mut F) -> Option<K>
    where
        F: FnMut(&K) -> bool + Unconditional,
        ensures seeks {
            specs.visiting.Seeks (specs.visiting.OnKeys F-FnMut.post) (specs.raw.progress self.old next.old test.old)
              (specs.visiting.as_entry result) (specs.raw.progress self.new next.new test.new)
        }
        ensures hashes { specs.raw.KeepsHashes self.old self.new }
    {
        let mut on_key = move |key: &K, _value: &mut ()| -> bool
            ensures { F-FnMut.post test.old key result after.test.old × (after.test.new ≡ test.new) }
        { (*test)(key) };
        let (key, _) = self.extract(next, &mut on_key)?;
        Some(key)
    }
}
