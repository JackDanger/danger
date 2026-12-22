// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loop versioning. A loop gets a second version that holds words of memory in registers. Its own
//! turns enter that once a turn has read the words, and take over where a write may meet a word.
//! `sums` and `last` write versions of other kinds, under the same check.

pub mod abreast;
pub mod check;
pub mod early;
mod last;
pub mod loops;
pub mod plan;
pub mod search;
mod sums;
pub mod write;
