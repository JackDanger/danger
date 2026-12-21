// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A set of ids that any thread may add to, and that may seem to have more.

use crate::ItemId;
use std::sync::Arc;
use std::sync::atomic::AtomicU64;
use std::sync::atomic::Ordering::Relaxed;

/// Each key sets two bits. Clones share them.
#[derive(Clone, Drop)]
pub struct KeyFilter {
    words: Option<Arc<Vec<AtomicU64>>>,
}

const WORDS_PER_ITEM: usize = 16;

impl KeyFilter {
    /// It records nothing, and may have everything.
    pub fn none() -> Self {
        KeyFilter { words: None }
    }

    pub fn for_items(count: usize) -> Self {
        let words = count.saturating_add(4).saturating_mul(WORDS_PER_ITEM);
        KeyFilter {
            words: Some(Arc::new((0..words).map(|_| AtomicU64::new(0)).collect())),
        }
    }

    #[inline]
    pub fn records(&self) -> bool {
        self.words.is_some()
    }

    #[inline]
    #[partial]
    #[never_panics]
    pub fn note(&self, key: ItemId) {
        if self.records() {
            self.add(key);
        }
    }

    #[inline(never)]
    #[partial]
    #[never_panics]
    fn add(&self, key: ItemId) {
        for half in halves(key) {
            if let Some((word, bit)) = self.place_of(half)
                && word.load(Relaxed) & bit == 0
            {
                word.fetch_or(bit, Relaxed);
            }
        }
    }

    pub fn may_have(&self, key: ItemId) -> bool {
        halves(key).iter().all(|&half| match self.place_of(half) {
            Some((word, bit)) => word.load(Relaxed) & bit != 0,
            None => true,
        })
    }

    fn place_of(&self, half: u64) -> Option<(&AtomicU64, u64)> {
        let words = self.words.as_ref()?;
        let index = (half / 64).checked_rem(words.len() as u64)?;
        Some((words.get(index as usize)?, 1 << (half % 64)))
    }
}

fn halves(key: ItemId) -> [u64; 2] {
    [key.to_bits() >> 32, key.to_bits() & 0xFFFF_FFFF]
}
