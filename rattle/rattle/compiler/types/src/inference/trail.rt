// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The unknowns that have been set, in order.

ghost { from Rattle.types.specs.Layout.Trail use Records, Rises };
ghost { from Rattle.types.types use inference-trail-Step as Step, table-Ty as Ty };
ghost { from native.List use get_elem? as slice_get };

use crate::{Ty, UnknownKind};
use std::marker::Model;

#[derive(Clone, Copy)]
pub(crate) struct Step {
    pub(crate) unknown: u32,
    pub(crate) kind: UnknownKind,
    /// The newest type that this step or an earlier one chose.
    newest: u32,
}

#[derive(Drop)]
pub(crate) struct Trail {
    steps: Vec<Step>,
    ghost invariant: {
        Rises steps
    },
}

impl Model for Trail {
    ghost Value = { List Step };

    ghost Trail = {
        λ steps. steps
    };
}

impl Trail {
    pub(crate) fn new() -> Self {
        Trail { steps: Vec::new() }
    }

    #[inline]
    pub(crate) fn push(&mut self, unknown: u32, kind: UnknownKind, ty: Ty)
        ensures added { Records self.new unknown ty }
        ensures kept {
            (other : ℕ) (its : Ty) → Records self.old other its → Records self.new other its
        }
    {
        let before = newest(self.steps.as_slice());
        self.steps.push(Step {
            unknown,
            kind,
            newest: before.max(ty.index()),
        });
    }

    pub(crate) fn steps(&self) -> &[Step] {
        self.steps.as_slice()
    }

    /// Gives `None` once no step chose a type from `first` on.
    pub(crate) fn pop_from(&mut self, first: u32) -> Option<Step>
        ensures done {
            result ≡ None
            → (other : ℕ) (its : Ty) → Records self.old other its
            → Records self.new other its × (its.index < first)
        }
        ensures kept {
            (step : Step)
            → result ≡ Some step
            → (other : ℕ) (its : Ty) → step.unknown ≢ other
            → Records self.old other its
            → Records self.new other its
        }
    {
        if newest(self.steps.as_slice()) < first {
            return None;
        }
        self.steps.pop()
    }
}

#[inline]
fn newest(steps: &[Step]) -> u32
    requires { Rises steps.now }
    ensures { (i : ℕ) (step : Step) → slice_get steps.now i ≡ Some step → step.newest ≤ result }
{
    match steps.len() {
        0 => 0,
        count => steps[count - 1].newest,
    }
}
