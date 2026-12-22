// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Counting that ends the process where no table could hold more.

/// `count` is the length of a table, a list or an item's bytes, or a position in one.
#[inline]
pub fn to_u32(count: usize) -> u32
    ensures { result ≡ count }
{
    if count > limits::MAX_IDS as usize {
        crate::table_is_full();
    }
    count as u32
}
