// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which batches are new, so that a check of every definition needn't read the old ones again.

use object::{Batch, Object};
use std::sync::Arc;

#[derive(Drop)]
pub struct Seen {
    objects: Vec<Arc<Object>>,
}

impl Seen {
    #[never_panics]
    pub fn new() -> Self {
        Seen {
            objects: Vec::new(),
        }
    }

    /// Gives every batch that the last call's objects lacked, and perhaps some others.
    #[never_panics]
    pub fn take_new(&mut self, objects: &[Arc<Object>]) -> Vec<Batch> {
        let mut found = Vec::new();
        for (position, object) in objects.iter().enumerate() {
            match self.objects.get(position) {
                Some(old) if Arc::ptr_eq(old, object) => {}
                Some(old) => add_new(old.batches(), object.batches(), &mut found),
                None => add_new(&[], object.batches(), &mut found),
            }
        }

        self.objects = objects.to_vec();
        found
    }
}

/// An edit leaves most batches as far from the start as they were, or else as far from the end.
#[never_panics]
pub(super) fn add_new(old: &[Batch], new: &[Batch], out: &mut Vec<Batch>) {
    let shift = old.len().wrapping_sub(new.len());
    for (position, batch) in new.iter().enumerate() {
        if !is_at(batch, old, position) && !is_at(batch, old, position.wrapping_add(shift)) {
            out.push(batch.clone());
        }
    }
}

#[inline(always)]
#[never_panics]
fn is_at(batch: &Batch, all: &[Batch], position: usize) -> bool {
    matches!(all.get(position), Some(it) if it.is_shared_with(batch))
}
