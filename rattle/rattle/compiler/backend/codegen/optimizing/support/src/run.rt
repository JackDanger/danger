// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs of rows in a table.

use ids::Run;

pub const EMPTY: Run = Run { first: 0, len: 0 };

/// The rows from `first` up to `count`.
pub fn from(first: usize, count: usize) -> Run
    requires { (first ≤ count) × (count < 2 ^ 32) }
    ensures { (result.first ≡ first) × (result.len ≡ count - first) }
{
    Run {
        first: first as u32,
        len: (count - first) as u32,
    }
}

/// Whether the run lies among the first `count` rows.
pub fn within(run: Run, count: usize) -> bool
    ensures { result ≡ leb (run.first + run.len) count }
{
    run.first as usize + run.len as usize <= count
}
