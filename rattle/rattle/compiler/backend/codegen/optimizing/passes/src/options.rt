// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which passes run.

#[derive(Clone, Copy)]
pub struct Options {
    pub simplifies: bool,
    pub unrolls: bool,
    pub vectorizes: bool,
    /// Joins pairs of 128-bit instructions.
    pub doubles: bool,
    pub splits_live_ranges: bool,
    /// Writes the common last lines of blocks once.
    pub shares_tails: bool,
}

impl Options {
    pub fn usual() -> Options {
        Options {
            simplifies: true,
            unrolls: true,
            vectorizes: true,
            doubles: true,
            splits_live_ranges: true,
            shares_tails: true,
        }
    }
}
