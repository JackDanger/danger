// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Removing some of a vector's entries, with contracts about the keys that stay.

use ::alloc::Gap;
use crate::vec::Vec;

/// Keeps the last of each run of equal keys.
#[partial]
#[never_panics]
pub(super) fn deduped<K: Ord + Drop, V: Drop>(entries: Vec<(K, V)>) -> Vec<(K, V)>
    ensures { result ≡ specs.nodes.lasts K-Ord.cmp entries }
{
    let mut gap = Gap::whole(entries);
    while gap.len() > 1 {
        let ahead = gap.middle();
        if K::cmp(&ahead[0].0, &ahead[1].0).is_eq() { gap.drop_first() } else { gap.keep_first() }
    }
    gap.close()
}
