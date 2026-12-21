// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function once it is optimized.

use mir::PackedFunction;
use mir_library::Hint;

#[derive(Drop)]
pub struct Finished {
    pub function: PackedFunction,
    pub summary: Summary,
}

/// What its callers weigh.
#[derive(Clone, Copy)]
pub struct Summary {
    pub hint: Hint,
    /// What inlining it costs, with its frame. A function with no size is never inlined.
    pub size: Option<u32>,
    /// The same, even if its callers don't wait for it.
    pub last_size: Option<u32>,
    /// About how many instructions it takes.
    pub cost: u32,
    /// The bytes of its storages beyond those of its parameters.
    pub storage_bytes: u64,
    /// The bytes of its largest storage.
    pub buffer_bytes: u64,
    /// How deeply its loops nest.
    pub loop_depth: u32,
}
