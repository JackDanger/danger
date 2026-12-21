// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A table that threads fill by id.

use base::ItemId;
use std::sync::Mutex;

/// With several shards for each thread, few have to wait.
const SHARDS_PER_THREAD: usize = 4;

#[derive(Drop)]
pub struct Locks<T> {
    shards: Vec<Mutex<T>>,
    ghost has_shards: { 0 < length shards },
}

impl<T: Default + Drop> Locks<T> {
    #[never_panics]
    pub fn new(threads: usize) -> Self {
        let mut shards = Vec::new();
        for _shard in 1..threads.saturating_mul(SHARDS_PER_THREAD) {
            shards.push(Mutex::new(T::default()));
        }
        shards.push(Mutex::new(T::default()));
        Locks { shards }
    }

    /// The shard that has this id.
    #[total]
    pub fn of(&self, id: ItemId) -> &Mutex<T> {
        let low = (id.to_bits() & 0xffff_ffff) as usize;
        &self.shards[low % self.shards.len()]
    }
}
