// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lets several threads build one module's definitions.

use std::sync::Mutex;
use std::sync::PoisonError;

use crate::module::Module;

/// A thread defines items in a part of its own, where it counts location ids from 0. A part is plain data
/// until a check, so nothing ties it to that thread.
pub struct Parts {
    empty: Module,
    /// How many definitions they have in all.
    total: usize,
    /// Each with its position, and how many location ids it has.
    finished: Mutex<Vec<(usize, Module, u32)>>,
}

/// The host shares it between threads.
const _: fn() = || {
    fn is_shareable<T: Send + Sync>() {}
    is_shareable::<Parts>();
};

impl Parts {
    pub fn of(module: &Module, total: usize) -> Parts {
        Parts {
            empty: module.new_part(),
            total,
            finished: Mutex::default(),
        }
    }

    /// Only its definitions count.
    pub fn begin(&self) -> Module {
        self.empty.new_part()
    }

    /// Its position is how many definitions the parts before it have.
    pub fn finish(&self, position: usize, part: Module, location_count: u32) {
        part.sum_terms();
        let finished = self.finished.lock();
        let mut finished = finished.unwrap_or_else(PoisonError::into_inner);
        finished.push((position, part, location_count));
    }

    /// Adds their definitions in order. Each part's location ids come after those of the one before, from
    /// `first_location_id` on. If the parts overlap or one is missing, a check refuses the module.
    pub fn add_to(self, module: &mut Module, first_location_id: u32) {
        let finished = self.finished.into_inner();
        let mut finished = finished.unwrap_or_else(PoisonError::into_inner);
        finished.sort_by_key(|(position, ..)| *position);

        let (mut first, mut added) = (first_location_id, 0);
        for (position, part, count) in finished {
            module.has_wrong_parts |= position != added;
            added += part.definitions.len();
            module.add_part(part, first);
            first += count;
        }
        module.has_wrong_parts |= added != self.total;
    }
}
