// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::cmp::Ordering;
use crate::slice::comparing::{are_equal, order};

impl Default for &str {
    ghost is_default = { λ it. it.now ≡ [] };

    #[inline]
    fn default() -> Self {
        ""
    }
}

impl PartialEq for &str {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        are_equal(self.bytes, other.bytes)
    }
}

impl Eq for &str {}

impl PartialOrd for &str {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(order(self.bytes, other.bytes))
    }
}

impl Ord for &str {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        order(self.bytes, other.bytes)
    }
}
