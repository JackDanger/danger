// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A branch or a loop keeps the fields that a struct's model forgets.

use core::marker::Model;

#[derive(Drop)]
pub struct Gauge {
    reading: u8,
    limit: u8,
    is_seen: bool,
    ghost fits: { reading ≤ limit },
}

impl Model for Gauge {
    ghost Value = { ℕ };
    ghost Gauge = { λ reading _ _. reading };
}

impl Gauge {
    /// The first use of a field is inside the branch.
    pub fn spare(&self, is_counted: bool) -> u8 {
        let used = if is_counted { self.limit / 2 } else { 0 };
        self.limit - used
    }

    pub fn look(&mut self, is_awake: bool) -> bool
        ensures same { self.new ≡ self.old }
        ensures seen { is_awake ≡ true → result ≡ true }
    {
        if is_awake {
            self.is_seen = true;
        }
        self.is_seen
    }

    /// The invariant doesn't hold at the join.
    pub fn fill(&mut self, is_quiet: bool) {
        self.reading = 200;
        if !is_quiet {
            self.is_seen = false;
        }
        self.limit = 200;
    }

    pub fn climb(&mut self) -> u8
        ensures { result ≡ self.new }
    {
        let limit = self.limit;
        while self.reading < self.limit {
            self.reading += 1;
        }
        limit
    }
}
