// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The sizes that the flat backend's passes are tuned to.

/// How often a function is built after unrolling. The first build folds the turns, and the others follow
/// pointers that were kept in objects.
pub const BUILDS_AFTER_UNROLLING: u32 = 4;

/// Each turn that is written out moves all of the function. A run may do as much as moving the
/// function that it found this many times.
pub const MAX_UNROLLING_MOVES: u64 = 32;

/// How often a loop that is written out may test its counter.
pub const MAX_UNROLLED_TESTS: u32 = 17;

/// How many operations the turns of one loop may come to.
pub const MAX_UNROLLED_OPERATIONS: u32 = 1024;

/// How far above a loop its counter is set.
pub const MAX_STEPS_TO_A_COUNTER: u32 = 32;

/// The most operations that tests of one pair of values may span.
pub const MAX_DECIDED_SPAN: u32 = 128;

/// How often a span is shortened before it is given up.
pub const DECIDING_TRIES: u32 = 3;

/// How many operations it looks back over, for a value that it already has.
pub const MAX_RECALLED_STEPS: u32 = 32;

/// Finding what is live may take the work of so many passes over the code, and of the most rows.
pub const SWEEPING_ROUNDS: u32 = 32;

/// There, loops that are deeper than this don't wait for their turn.
pub const EXACT_SWEEPING_ROUNDS: u32 = 6;

/// Shorter chains of tests are left alone.
pub const FEWEST_SEARCHED_KEYS: u32 = 8;

/// An arm with fewer keys tests them in turn.
pub const FEWEST_SHARED_KEYS: u32 = 4;

/// Tests are counted for this many groups of values.
pub const TESTED_GROUPS: usize = 32;

/// How many structs of one field may be around a vector.
pub const MAX_VECTOR_WRAPPERS: u32 = 4;

/// How many types may be around a float.
pub const MAX_FLOAT_WRAPPERS: u32 = 5;

/// How many fields of a type are looked at, for a float.
pub const MAX_FLOAT_FIELDS: u64 = 16;

/// How many values that took turns in a room are looked at before it is used again.
pub const MAX_SPENT_ROOMS: u32 = 1024;

/// How many instructions are searched for the end of a value's use.
pub const MAX_STEPS_TO_A_LAST_USE: u32 = 1024;

/// Tags with gaps take four operations for each variant, at each read. A function may always read one
/// by this many operations,
pub const SHORT_TAG_CHAIN: u64 = 256;

/// and by more only while it has no more than this.
pub const MAX_OPERATIONS_WITH_TAG_CHAINS: u64 = 1 << 19;

/// A body of fewer bytes has too few reads of tags to be left as it was written.
pub const FEWEST_BYTES_WITH_MANY_TAGS: usize = 4096;

/// The most for a specialized body's reads of variants times an enum's tags with gaps.
pub const MAX_TAG_TESTS: usize = 1 << 17;

/// A function's first object gets this many, the second half of them, and so on down to that.
pub const MAX_STEPS_TO_FIRST_LAST_USE: u32 = 1 << 20;

/// How near after a branch the next test or choice has to be, for the two to be decided together.
pub const MAX_STEPS_TO_A_SECOND_TEST: u32 = 8;

/// How many calls are counted, to price saving a register around them.
pub const MAX_COUNTED_SAVES: u32 = 9;
