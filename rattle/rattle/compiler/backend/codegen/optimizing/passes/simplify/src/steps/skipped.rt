// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the pass had to leave out, for a person to read.

/// The check that refused a step.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Check {
    WellFormed,
    Ssa,
    Rename,
    Reshape,
    Hoist,
    Carried,
    Sunk,
    Packed,
    Merged,
    Idle,
    Versions,
}

/// The table that had no room.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Room {
    Liveness,
    Ssa,
    Equations,
    Function,
}

#[derive(Clone, Copy)]
pub enum Skip {
    Nothing,
    Refused { check: Check },
    NoRoom { table: Room },
    /// It has loops, and is too large for the steps that copy them.
    TooLargeToGrow,
}

#[derive(Clone, Copy)]
pub struct Skipped {
    pub first: Skip,
    pub count: u32,
}

pub const NONE: Skipped = Skipped {
    first: Skip::Nothing,
    count: 0,
};

impl Skipped {
    pub fn add(&mut self, skip: Skip) {
        if self.count == 0 {
            self.first = skip;
        }
        self.count = self.count.saturating_add(1);
    }

    /// For what left nothing half way, so it isn't counted, and gives way to what is.
    pub fn mention(&mut self, skip: Skip) {
        if self.count == 0 {
            self.first = skip;
        }
    }
}
