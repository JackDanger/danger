// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The names given so far.

ghost { from Rattle.derivation.specs.Handles.Sizes use total as total_ };

use std::collections::HashMap;
use std::marker::Model;

/// Each name, with the last count that was added to it.
#[derive(Drop)]
pub(crate) struct Taken {
    counts: HashMap<String, u64>,
}

impl Model for Taken {
    ghost Value = { ℕ };

    ghost Taken = {
        λ counts. total_ counts
    };
}

impl Taken {
    pub(crate) fn new() -> Self
        ensures { result ≡ 0 }
    {
        Taken {
            counts: HashMap::new(),
        }
    }

    pub(crate) fn contains(&self, name: &String) -> bool {
        self.counts.contains_key(name)
    }

    /// Gives how often the name is now taken.
    pub(crate) fn take(&mut self, name: &String) -> u64
        requires { self.old < 18446744073709551615 }
        ensures { self.new ≡ self.old + 1 }
    {
        let count = self.counts.get(name).copied().unwrap_or(0) + 1;
        self.counts.insert(name.clone(), count);
        count
    }
}
