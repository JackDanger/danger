// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An associated type outlives its trait's lifetime already, so a call picks no shorter life for the `u8`.

pub trait Store<'t, Key> {
    type Entry;

    fn entry(&self) -> &Self::Entry;

    fn either<'x>(&'x self, key: &'x Key) -> &'x u8;

    fn count(&self) -> u8;

    final fn counted(&self) -> u8 {
        self.count()
    }
}

pub fn case<'t, S: Store<'t, u8>>(store: &S) -> u8 {
    store.counted()
}
