// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What earlier tries at a build have shown to grow too much.

use base::ItemId;
use std::collections::HashSet;

/// After this many tries that find more, every function is held back.
const MOST_TRIES: u32 = 4;

/// The functions that grew until the code generator gave them large frames. Their small locals count
/// against the limit on their frames.
#[derive(Drop)]
pub struct Outgrown {
    ids: HashSet<u64>,
    tries: u32,
}

impl Outgrown {
    pub fn none() -> Outgrown {
        Outgrown {
            ids: HashSet::new(),
            tries: 0,
        }
    }

    pub fn contains(&self, id: ItemId) -> bool {
        self.tries > MOST_TRIES || (self.tries > 0 && self.ids.contains(&id.to_bits()))
    }

    /// Those that one try found.
    pub fn add(&mut self, ids: &[ItemId]) {
        for id in ids {
            self.ids.insert(id.to_bits());
        }
        self.tries = self.tries.saturating_add(1);
    }
}
