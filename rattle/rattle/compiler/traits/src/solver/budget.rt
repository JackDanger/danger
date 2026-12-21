// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How far a search may go.

ghost { from Rattle.types.specs.Ranges use HasGoal };

use crate::bounds::{are_equal, trait_in};
use base::ItemId;
use types::proved::Inference;
use types::{Goal, Head, Items, Ty};

/// What is left for a goal and those that it leads to. It is copied at each step, so it is kept
/// small: a type that no table has stands for none.
#[derive(Clone, Copy)]
pub(crate) struct Budget {
    /// The most that `Inference::spent` may reach. Each step makes types.
    pub(super) types: u64,
    /// A bound that is waiting for this one. It moves when `counted` passes a power of two, so a
    /// search that goes in a circle soon comes back to it.
    marked_trait: ItemId,
    marked_type: Ty,
    /// What the latest step was about.
    subject: Ty,
    /// The first subject, or the latest that was smaller than this and so got `full_depth` again.
    smallest: Ty,
    /// Only steps that may lead to ever larger types use this up.
    pub(super) depth: u32,
    full_depth: u32,
    /// How many bounds were about a type that wasn't smaller.
    counted: u32,
    /// Whether a bound with no witness ends the whole search, since nothing asks how it failed.
    pub(super) stops_early: bool,
}

/// A trait and its `Self`, or the whole bound if there is more to it.
type Sought = (ItemId, Ty);

#[derive(Clone, Copy)]
pub(super) enum Stepped {
    To(Budget),
    /// The witness would be a part of itself.
    InCircle,
    GaveUp,
}

impl Budget {
    pub(crate) fn new(items: &Items, inference: &Inference) -> Self {
        let (limits, none) = (items.limits(), Ty::from_index(u32::MAX));
        Budget {
            types: inference
                .spent()
                .saturating_add(limits.max_goal_types() as u64),
            marked_trait: ItemId::from_bits(0),
            marked_type: none,
            subject: none,
            smallest: none,
            depth: limits.search_depth(),
            full_depth: limits.search_depth(),
            counted: 0,
            stops_early: false,
        }
    }

    pub(super) fn stopping_early(self, stops_early: bool) -> Self {
        Budget {
            stops_early,
            ..self
        }
    }

    /// With `cuts_circles` false, a circle goes on until the depth runs out.
    #[inline]
    pub(super) fn step_to(&self, inference: &Inference, goal: Goal, cuts_circles: bool) -> Stepped
        requires { HasGoal inference.now.table goal }
    {
        let (subject, sought) = subject_of(inference, goal);
        self.step(inference, subject, sought.filter(|_| cuts_circles))
    }

    #[inline(always)]
    pub(super) fn step(
        &self,
        inference: &Inference,
        subject: Ty,
        sought: Option<Sought>,
    ) -> Stepped {
        if inference.spent() > self.types {
            inference.give_up();
            return Stepped::GaveUp;
        }
        if inference.is_smaller(subject, self.smallest) {
            return Stepped::To(Budget {
                depth: self.full_depth,
                subject,
                smallest: subject,
                ..*self
            });
        }
        if inference.is_smaller(subject, self.subject) {
            return Stepped::To(Budget { subject, ..*self });
        }
        if self.is_marked(inference, sought) {
            return Stepped::InCircle;
        }
        let cost = !self.ends_or_repeats(inference, subject, sought);
        let Some(depth) = self.depth.checked_sub(cost as u32) else {
            inference.give_up();
            return Stepped::GaveUp;
        };

        let mut next = Budget {
            depth,
            subject,
            ..*self
        };
        if self.smallest.index() == u32::MAX {
            next.smallest = subject;
        }
        if let Some((trait_id, whole)) = sought {
            next.counted = self.counted.saturating_add(1);
            if next.counted.is_power_of_two() {
                next.marked_trait = trait_id;
                next.marked_type = whole;
            }
        }
        Stepped::To(next)
    }

    /// There are only so many traits to ask of one type, and so many types with no arguments.
    #[inline]
    fn ends_or_repeats(&self, inference: &Inference, subject: Ty, sought: Option<Sought>) -> bool {
        let table = inference.table();
        matches!(sought, Some((_, whole)) if whole == subject)
            && table.has(subject)
            && (inference.children(subject).is_empty()
                || (table.has(self.subject)
                    && inference.resolve(self.subject) == inference.resolve(subject)))
    }

    #[inline]
    fn is_marked(&self, inference: &Inference, sought: Option<Sought>) -> bool {
        let Some((trait_id, whole)) = sought else {
            return false;
        };
        self.marked_trait == trait_id
            && inference.table().has(self.marked_type)
            && inference.table().has(whole)
            && are_equal(inference, self.marked_type, whole)
    }
}

/// What a step to this goal is about, and the bound if its witness is sought.
#[inline]
fn subject_of(inference: &Inference, goal: Goal) -> (Ty, Option<Sought>)
    requires { HasGoal inference.now.table goal }
{
    match goal {
        Goal::Part { witness, .. } => match inference.node(witness) {
            // A family's witness is made anew at each step, so only its outer one can get smaller.
            (Head::Apply(_), &[outer, ..]) => (outer, None),
            _ => (witness, None),
        },
        // A known witness is checked by taking it apart.
        Goal::Holds { witness, .. } if inference.unknown_kind(witness).is_none() => (witness, None),
        Goal::Holds { bound, .. } => {
            let (subject, whole) = match inference.children(bound) {
                &[only] => (only, only),
                &[first, ..] => (first, bound),
                _ => (bound, bound),
            };
            (
                subject,
                trait_in(inference.head(bound)).map(|id| (id, whole)),
            )
        }
    }
}
