// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Computes a constant again once a scalar that its code names becomes known. A layer waits for every
//! scalar, so only leftovers need this.
//!
//! A body's promoted statics are numbered in order, and which borrows it promotes depends on which
//! scalars are known. So the older value may point to what is now another static.

use super::worker::Settled;
use super::{Round, add_owners, settle};
use crate::scope::Scope;
use base::ItemId;
use lower::Lowered;
use mir::{Constant, Declaration};
use std::collections::HashMap;

/// The values with pointers that were computed outside the layers.
#[derive(Drop)]
pub(super) struct EarlyValues {
    /// Their constants, in order. One that was computed again is listed again.
    constants: Vec<ItemId>,
    /// Where each scalar's first reader is among them.
    first_readers: HashMap<ItemId, usize>,
}

impl EarlyValues {
    pub(super) fn new() -> Self {
        EarlyValues {
            constants: Vec::new(),
            first_readers: HashMap::new(),
        }
    }

    fn add(&mut self, id: ItemId, scalars: &[ItemId]) {
        for &scalar in scalars {
            self.first_readers
                .entry(scalar)
                .or_insert(self.constants.len());
        }
        self.constants.push(id);
    }

    /// The scalar's first reader and every later constant, since those may have copied its pointers.
    fn since_reading(&self, scalar: ItemId) -> Option<&[ItemId]> {
        self.constants.get(*self.first_readers.get(&scalar)?..)
    }
}

impl Round<'_> {
    /// A scalar has no `value`. Those that it makes stale go back on the stack, in the same order.
    pub(super) fn settle_alone(
        &mut self,
        scope: &mut Scope,
        id: ItemId,
        settled: Settled,
        first_read: usize,
        stack: &mut Vec<(ItemId, bool)>,
    ) {
        if let Some(value) = &settled.value {
            if points_to_static(value) {
                let scalars = self
                    .scratch
                    .reads_among(first_read, &scope.computing.scalars);
                self.early.add(id, &scalars);
            }
        } else if let Some(stale) = self.early.since_reading(id) {
            for &other in stale.iter().rev() {
                if scope.computing.values.remove(&other).is_some() {
                    stack.push((other, true));
                }
            }
        }
        settle(scope, id, settled);
        add_owners(scope, &self.scratch.take_owners());
    }
}

fn points_to_static(value: &Lowered) -> bool {
    for (_, declaration) in value.declarations() {
        if let Declaration::Static(it) = &declaration.get() {
            for part in it.initial.parts() {
                if matches!(part, Constant::Static(..)) {
                    return true;
                }
            }
        }
    }
    false
}
