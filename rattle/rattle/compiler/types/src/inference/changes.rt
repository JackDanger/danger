// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What has happened to the unknowns so far.

use super::Inference;

impl Inference {
    pub fn change_count(&self) -> usize {
        self.unknowns.change_count()
    }

    /// An unknown that was set, and one that this may have limited to numbers. It may also name
    /// unknowns that didn't change. Only a `rewind` takes changes back, and then only its own.
    pub fn change(&self, index: usize) -> Option<(u32, Option<u32>)> {
        self.unknowns.change(&self.table, index)
    }

    /// Points each unknown straight at its type. No earlier checkpoint may be used afterwards.
    pub fn shorten_chains(&mut self)
        ensures { self.new.table ≡ self.old.table }
    {
        self.unknowns.shorten_chains(&self.table);
    }
}
