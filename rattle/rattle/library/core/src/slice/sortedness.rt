// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Asking about a slice's order, without sorting it.

use super::RefSlice;

impl<'a, T> RefSlice<'a, T> {
    #[partial]
    pub fn is_sorted_by<F>(self, mut is_in_order: F) -> bool
    where
        F: FnMut(&'a T, &'a T) -> bool + Unconditional + Drop,
    {
        let Some((mut earlier, rest)) = self.split_first() else {
            return true;
        };
        for later in rest {
            if !is_in_order(earlier, later) {
                return false;
            }
            earlier = later;
        }
        true
    }

    #[partial]
    pub fn is_sorted_by_key<F, K>(self, mut key_of: F) -> bool
    where
        F: FnMut(&'a T) -> K + Unconditional + Drop,
        K: PartialOrd + Drop,
    {
        let Some((first, rest)) = self.split_first() else {
            return true;
        };
        let mut earlier = key_of(first);
        for item in rest {
            let later = key_of(item);
            if !(earlier <= later) {
                return false;
            }
            earlier = later;
        }
        true
    }
}
