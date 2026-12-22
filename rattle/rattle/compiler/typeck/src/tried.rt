// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which goals aren't worth trying again yet. [`Sleepers`](crate::sleepers::Sleepers) does this for a
//! long list, by the same rule: a stuck goal stays so until one of its unknowns changes.

use crate::context::Context;
use crate::sleepers::Role;
use types::{Goal, Ty};

const MOST_GOALS: usize = 16;

#[derive(Clone, Copy)]
struct Stuck {
    goal: (Ty, Ty, Option<u32>),
    /// A bit for each, which others may share.
    unknowns: u64,
    gives_nothing: bool,
}

/// Goals that were stuck when the solver last tried them, with none of their unknowns changed since.
#[derive(Drop)]
pub(crate) struct Tried {
    goals: Vec<Stuck>,
    /// How many of the inference's changes have been heeded.
    heeded: usize,
}

impl Tried {
    pub(crate) fn new() -> Self {
        Tried {
            goals: Vec::new(),
            heeded: 0,
        }
    }

    pub(crate) fn add(&mut self, cx: &Context<'_>, goal: Goal, unknowns: &[(u32, Role)]) {
        self.heed(cx);
        if self.goals.len() < MOST_GOALS {
            self.goals.push(Stuck {
                goal: key_of(goal),
                unknowns: bits_of(unknowns),
                gives_nothing: false,
            });
        }
    }

    pub(crate) fn is_stuck(&mut self, cx: &Context<'_>, goal: Goal) -> bool {
        self.find(cx, goal).is_some()
    }

    /// Whether nothing could be deduced from it either.
    pub(crate) fn gives_nothing(&mut self, cx: &Context<'_>, goal: Goal) -> bool {
        matches!(self.find(cx, goal), Some(it) if it.gives_nothing)
    }

    pub(crate) fn gave_nothing(&mut self, cx: &Context<'_>, goal: Goal) {
        if let Some(it) = self.find(cx, goal) {
            it.gives_nothing = true;
        }
    }

    #[inline]
    fn find(&mut self, cx: &Context<'_>, goal: Goal) -> Option<&mut Stuck> {
        if self.goals.is_empty() {
            return None;
        }
        self.heed(cx);
        let key = key_of(goal);
        self.goals.iter_mut().find(|it| it.goal == key)
    }

    fn heed(&mut self, cx: &Context<'_>) {
        if self.goals.is_empty() {
            self.heeded = cx.change_count();
        }
        let mut changed = 0;
        while let Some((set, narrowed)) = cx.change(self.heeded) {
            self.heeded = self.heeded.saturating_add(1);
            changed |= bit_of(set) | bit_of(narrowed.unwrap_or(set));
        }
        if changed != 0 {
            self.goals.retain(|it| it.unknowns & changed == 0);
        }
    }
}

fn key_of(goal: Goal) -> (Ty, Ty, Option<u32>) {
    match goal {
        Goal::Holds { bound, witness } => (bound, witness, None),
        Goal::Part { witness, index, ty } => (witness, ty, Some(index)),
    }
}

/// With none to wait for, any change is worth a try.
fn bits_of(unknowns: &[(u32, Role)]) -> u64 {
    let mut bits = if unknowns.is_empty() { u64::MAX } else { 0 };
    for &(unknown, _) in unknowns {
        bits |= bit_of(unknown);
    }
    bits
}

fn bit_of(unknown: u32) -> u64 {
    1 << (unknown % 64)
}
