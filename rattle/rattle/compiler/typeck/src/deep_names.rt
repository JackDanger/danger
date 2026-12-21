// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An index of the variables in scope, apart from the first few, which a scan finds sooner.

use std::collections::HashMap;

/// How many names come before the indexed ones.
pub(crate) const SHALLOW: usize = 32;

/// It may still list names that have left the scope, until another takes their place.
#[derive(Drop)]
pub(crate) struct DeepNames {
    /// The position of the latest name with each hash.
    latest: HashMap<u64, usize>,
    /// Each name's hash, and the position of the one before with that hash.
    entries: Vec<(u64, Option<usize>)>,
}

impl DeepNames {
    #[inline]
    pub(crate) fn new() -> Self {
        DeepNames {
            latest: HashMap::new(),
            entries: Vec::new(),
        }
    }

    /// This is now the last name in scope.
    pub(crate) fn set(&mut self, position: usize, text: &[u8]) {
        while self.entries.len() > position.saturating_sub(SHALLOW) {
            self.pop();
        }
        let hash = hash_of(text);
        let before = self.latest.insert(hash, position);
        self.entries.push((hash, before));
    }

    fn pop(&mut self) {
        match self.entries.pop() {
            Some((hash, Some(before))) => {
                self.latest.insert(hash, before);
            }
            Some((hash, None)) => {
                self.latest.remove(&hash);
            }
            None => {}
        }
    }

    /// The last position that may have this name.
    pub(crate) fn last(&self, text: &[u8]) -> Option<usize> {
        self.latest.get(&hash_of(text)).copied()
    }

    /// The one before that.
    pub(crate) fn before(&self, position: usize) -> Option<usize> {
        self.entries.get(position.checked_sub(SHALLOW)?)?.1
    }
}

fn hash_of(text: &[u8]) -> u64 {
    let mut hash: u64 = 0;
    for &byte in text {
        hash = hash.wrapping_mul(257).wrapping_add(byte as u64);
    }
    hash
}
