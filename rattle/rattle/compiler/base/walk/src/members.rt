// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use limits::MAX_SEARCHED_ITEMS;
use std::collections::HashSet;
use std::hash::Hash;

/// Searches a list that only grows. Give it the same list each time.
#[derive(Drop)]
#[keyed_by(Eq, Hash)]
pub struct Members<T: Copy + Eq + Hash> {
    /// The list's first `hashed_count` items. A short list isn't hashed.
    hashed: HashSet<T>,
    hashed_count: usize,
}

impl<T: Copy + Eq + Hash> Members<T> {
    #[inline]
    pub fn new() -> Self {
        Members {
            hashed: HashSet::new(),
            hashed_count: 0,
        }
    }

    #[inline]
    pub fn contains(&mut self, list: &[T], item: T) -> bool {
        if list.len() <= MAX_SEARCHED_ITEMS {
            return list.contains(&item);
        }
        self.hash_all(list);
        self.hashed.contains(&item)
    }

    fn hash_all(&mut self, list: &[T]) {
        while let Some(&item) = list.get(self.hashed_count) {
            self.hashed.insert(item);
            self.hashed_count += 1;
        }
    }
}
