// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which thread visits an item or makes an instance. No proof relies on it.

use base::ItemId;
use specializer::Locks;
use std::collections::HashSet;

#[derive(Drop)]
pub(crate) struct Claims {
    /// Each item and instance that some code names.
    reached: Locks<HashSet<u64>>,
    /// An instance may be named well before it is made.
    made: Locks<HashSet<u64>>,
}

impl Claims {
    pub(crate) fn new(threads: usize) -> Self {
        Claims {
            reached: Locks::new(threads),
            made: Locks::new(threads),
        }
    }

    /// Says whether it is this thread's to list.
    pub(crate) fn reach(&self, id: ItemId) -> bool {
        self.reached.of(id).lock().insert(id.to_bits())
    }

    /// Gives those that nobody had reached.
    pub(crate) fn reach_all(&self, ids: &[ItemId]) -> Vec<ItemId> {
        let mut reached = Vec::new();
        for &id in ids {
            if self.reach(id) {
                reached.push(id);
            }
        }
        reached
    }

    /// Says whether the instance is this thread's to make.
    pub(crate) fn make(&self, id: ItemId) -> bool {
        self.made.of(id).lock().insert(id.to_bits())
    }
}
