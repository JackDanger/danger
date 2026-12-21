// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How many threads there are, and how much work is worth one.

/// A loop with more helpers than this wakes all workers by one call.
pub const MAX_SINGLE_WAKES: usize = 8;

/// A crate with less source stays on one thread, since waking others takes longer than its loops.
pub const MIN_SHARED_SOURCE_BYTES: usize = 16 << 10;

/// Unless its macros make this many items.
pub const MIN_SHARED_ITEMS: usize = 256;

/// The pool's extra workers, which work in the place of callers that wait for their loops.
pub const SPARE_WORKERS: usize = 2;

/// A build that picks its number of threads starts on this many, and uses no fewer.
pub const OPENING_THREADS: usize = 8;

/// It takes one for each this many crates, if that is more.
pub const CRATES_PER_OPENING_THREAD: usize = 4;

/// Compiling this much source takes about as long as each pair of threads adds to a build.
pub const SOURCE_BYTES_PER_THREAD_COST: usize = 160;

/// A build with less source leaves its memory to the exit, as freeing it on many threads takes longer.
pub const SOURCE_BYTES_OF_A_BRIEF_BUILD: usize = 32 << 10;

/// A parallel loop splits each thread's share of the remaining work into this many chunks.
pub const CHUNKS_PER_SHARE: usize = 8;

/// A crate with less source than this resolves on one thread, which is faster. Macros may write most items.
pub const BYTES_TO_RESOLVE_IN_PARALLEL: usize = 64 << 10;

/// How many lookups or insertions are worth handing to another thread.
pub const CHEAP_STEPS_PER_TASK: usize = 512;

/// How many items' headers are worth handing to another thread. They share their buffers.
pub const HEADERS_PER_TASK: usize = 64;

/// How many items' proofs are generated at once, for each thread. More keep the threads busier, and take
/// more memory.
pub const PROVED_ITEMS_PER_THREAD: usize = 32;

/// How many generated definitions are worth handing to another thread, to copy them for antt.
pub const DEFINITIONS_PER_TASK: usize = 16;

/// How many batches are worth handing to another thread, to list what they name.
pub const BATCHES_PER_TASK: usize = 8;

/// The most batches whose code one thread makes in a row, with the same layouts.
pub const BATCHES_PER_SERIES: usize = 64;

/// How many such rows there are for each thread but the first, so that none is left idle.
pub const SERIES_PER_THREAD: usize = 4;
