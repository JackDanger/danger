// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Remembering failed trials. Each becomes a goal, which would repeat the trials that it waited for.

use super::pending::Trial;
use super::{Found, Solver};
use base::ItemId;
use std::collections::HashMap;
use types::Ty;
use types::proved::Inference;

/// How many trials fail before any is remembered.
const FORGOTTEN: u32 = 8;

/// The trials of one solver. A nested solver numbers its types apart, so its trials are left out.
#[derive(Drop)]
pub(super) struct Failures {
    nesting: u32,
    /// Only types below this index are remembered, since no trial forgets them.
    lasting: u32,
    forgotten: u32,
    /// The depth that was left to each trait and type.
    depths: HashMap<(ItemId, Ty), u32>,
}

impl Failures {
    #[inline]
    pub(super) fn new(solver: &Solver<'_>, inference: &Inference) -> Self {
        Failures {
            nesting: solver.nesting(),
            lasting: inference.count(),
            forgotten: 0,
            depths: HashMap::new(),
        }
    }

    /// What waits for an unsure trial may succeed later, so nothing more is remembered.
    #[inline]
    pub(super) fn stop_if_unsure(&mut self, found: Found) {
        if found == Found::Unsure {
            self.lasting = 0;
        }
    }

    /// Takes what a trial ended with.
    #[inline]
    pub(super) fn note(
        &mut self,
        solver: &Solver<'_>,
        inference: &Inference,
        trial: &Trial,
        found: Option<Ty>,
    ) {
        if found.is_some() || trial.budget.stops_early || solver.nesting() != self.nesting {
            return;
        }
        if self.forgotten < FORGOTTEN {
            self.forgotten += 1;
        } else if trial.ty.index() < self.lasting && inference.spent() <= trial.budget.types {
            self.depths
                .insert((trial.trait_id, trial.ty), trial.budget.depth);
        }
    }

    #[inline]
    pub(super) fn has(&self, solver: &Solver<'_>, trial: &Trial) -> bool {
        !self.depths.is_empty()
            && !trial.budget.stops_early
            && solver.nesting() == self.nesting
            && matches!(self.depths.get(&(trial.trait_id, trial.ty)), Some(&depth) if depth >= trial.budget.depth)
    }
}
