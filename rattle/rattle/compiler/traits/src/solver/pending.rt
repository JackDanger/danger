// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The work that a search returns instead of recursing, since searches nest as deeply as types do.
//! `run.rt` carries it out.

ghost { from Rattle.traits.specs.Assumptions use HasAsked, HasFound };
ghost {
  from Rattle.traits.specs.Pending use
    CanNest, IfNeeds, IsAdvanced, IsBuilt, IsFinding, IsPart, IsSolving
};
ghost { from Rattle.types.specs.Closure.Closed use Knows };
ghost { from Rattle.types.specs.Known use AddsFrom, WhereKnown };
ghost {
  from Rattle.types.specs.Ranges use AddsGoals, HasAll, HasGoal, HasGoalsFrom, KeepsFirst, count
};
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from RattleLemmas.Options use IfSome };

use super::by_impl::Using;
use super::rivals::Rivals;
use super::{Asked, Budget, Found, Progress, Stepped, progress_if};
use crate::assumed::Declared;
use crate::built_in::Requiring;
use crate::routes::names_a_witness;
use base::{ItemId, SmallVec};
use types::proved::Inference;
use types::{Asker, Checkpoint, Goal, Head, Item, Items, Table, Topic, Ty, UnknownKind};

/// A result, or the work that gives it.
#[derive(Drop)]
pub(crate) enum Outcome<T, Work> {
    Ready(T),
    Needs(Work),
}

pub(crate) type Finding<'a> = Outcome<Found, Search<'a>>;

pub(crate) type Solving<'a> = Outcome<Progress, Task<'a>>;

pub(crate) type SolvingPart<'a> = Outcome<Progress, (Wanted, Box<Unchosen<'a>>)>;

pub(crate) type PartOfImpl<'a> = Outcome<Ty, Box<Unchosen<'a>>>;

/// The witness that was being built, or the next trial that it needs.
pub(crate) type Advanced = Outcome<Ty, Trial>;

#[derive(Drop)]
pub(crate) enum Task<'a> {
    /// Solves them in rounds.
    Goals(Subgoals),
    /// Finds the witness, and then solves the subgoals.
    Bound(Subgoals, Holding, Search<'a>),
    /// Runs a nested solver, and then solves the subgoals.
    Part(Subgoals, Wanted, Box<Unchosen<'a>>),
    Search(Search<'a>),
}

/// The rest of a search for a witness. The boxes keep a `Finding` cheap to move.
#[derive(Drop)]
pub(crate) enum Search<'a> {
    Trial(Box<Building<'a>>, Trial),
    Declared(Box<Declared>),
    Rivals(Box<Rivals>),
}

/// A witness that is made of other witnesses.
#[derive(Drop)]
pub(crate) enum Building<'a> {
    Impl(Using<'a>),
    BuiltIn(Requiring<'a>),
}

impl<'a> Building<'a> {
    #[inline]
    pub(crate) fn into_finding(self, advanced: Advanced) -> Finding<'a>
        ensures has {
            (solver : _) (inference : _) (before after : _)
            → length before ≤ length after
            → IsAdvanced solver inference after self advanced
            → IsFinding solver inference before after result
        }
        ensures built { IsBuilt result }
    {
        match advanced {
            Outcome::Ready(witness) => Outcome::Ready(Found::Witness(witness)),
            Outcome::Needs(trial) => Outcome::Needs(Search::Trial(Box::new(self), trial)),
        }
    }
}

/// What to keep of the goal that led to others, once those are solved.
#[derive(Clone, Copy)]
pub(super) enum Remembered {
    Nothing,
    Answer(Goal),
    /// That the bounds of its witness's impl hold.
    Bounds(Goal),
}

/// The goals from `start` on.
#[derive(Clone, Copy)]
pub(crate) struct Subgoals {
    pub(super) budget: Budget,
    pub(super) start: usize,
    pub(super) remembered: Remembered,
}

impl Subgoals {
    pub(crate) fn afresh(items: &Items, inference: &Inference, start: usize) -> Self
        ensures { result.start ≡ start }
    {
        Subgoals {
            budget: Budget::new(items, inference),
            start,
            remembered: Remembered::Nothing,
        }
    }

    /// The subgoals come next if the goal that led to them was solved, and are dropped otherwise.
    #[inline]
    pub(super) fn after<'a>(self, progress: Progress, stack: &mut Vec<Goal>) -> Solving<'a>
        requires { self.start ≤ length stack.old }
        ensures kept { KeepsFirst self.start stack.old stack.new }
        ensures goals {
            (table : _)
            → HasGoalsFrom table self.start stack.old
            → HasGoalsFrom table self.start stack.new
        }
        ensures has {
            (solver : _) (inference : _)
            → IsSolving solver inference self.start stack.new result
        }
    {
        if progress != Progress::Solved {
            stack.truncate(self.start);
        } else if stack.len() > self.start {
            return Outcome::Needs(Task::Goals(self));
        }
        Outcome::Ready(progress)
    }
}

/// Whether the first step of a search would find only an unknown to go by.
#[inline]
pub(super) fn waits_for_unknown(inference: &Inference, goal: Goal) -> bool
    requires { HasGoal inference.now.table goal }
{
    match goal {
        Goal::Part { witness, .. } => inference.unknown_kind(witness).is_some(),
        Goal::Holds { bound, witness } => match inference.node(bound) {
            (
                Head::Bound {
                    binds: 0,
                    has_self: true,
                    ..
                },
                &[subject],
            ) => {
                inference.unknown_kind(subject) == Some(UnknownKind::Any)
                    && inference.unknown_kind(witness).is_some()
            }
            _ => false,
        },
    }
}

/// The goal that a bound has this witness.
#[derive(Clone, Copy)]
pub(crate) struct Holding {
    pub(super) bound: Ty,
    pub(super) witness: Ty,
}

/// A search for the witness of `ty: Trait`, kept only if it finds one and leaves no goal.
#[derive(Clone, Copy)]
pub(crate) struct Trial {
    pub(super) trait_id: ItemId,
    pub(super) ty: Ty,
    pub(super) budget: Budget,
    start: usize,
    checkpoint: Checkpoint,
}

impl Trial {
    #[inline]
    pub(crate) fn begin(
        at_once: Option<Budget>,
        inference: &Inference,
        trait_id: ItemId,
        ty: Ty,
        next: &Vec<Goal>,
    ) -> Option<Trial>
        ensures {
            IfSome result λ it.
              (it.trait_id ≡ trait_id)
              × (it.ty ≡ ty)
              × (it.start ≡ length next.now)
              × (it.checkpoint.types ≡ count inference.now.table)
        }
    {
        let Stepped::To(budget) = at_once?.step(inference, ty, Some((trait_id, ty))) else {
            return None;
        };
        Some(Trial {
            trait_id,
            ty,
            budget,
            start: next.len(),
            checkpoint: inference.checkpoint(),
        })
    }

    #[inline]
    pub(super) fn asked(&self, inference: &Inference) -> Asked
        requires { Has inference.now.table self.now.ty }
        ensures { HasAsked inference.now.table result × (result.trait_id ≡ self.now.trait_id) }
    {
        Asked {
            trait_id: self.trait_id,
            self_ty: inference.resolve(self.ty),
            whole: None,
            at_once: Some(self.budget),
        }
    }

    #[inline]
    pub(super) fn is_ended_by(&self, found: Found) -> bool {
        self.budget.stops_early && found == Found::Nothing
    }

    #[inline]
    pub(super) fn end(
        &self,
        asker: Option<Asker>,
        inference: &mut Inference,
        found: Found,
        next: &mut Vec<Goal>,
    ) -> Option<Ty>
        requires found { HasFound inference.old.table found }
        requires start { self.now.start ≤ length next.old }
        requires count { self.now.checkpoint.types ≤ count inference.old.table }
        ensures known { WhereKnown inference.old.table (λ items. Knows items inference.new.table) }
        ensures count { self.now.checkpoint.types ≤ count inference.new.table }
        ensures kept { KeepsFirst self.now.start next.old next.new }
        ensures length { length next.new ≡ self.now.start }
        ensures has { HasAny inference.new.table result }
    {
        if let Found::Witness(witness) = found
            && next.len() == self.start
        {
            let topic = Topic::WitnessAtOnce(self.trait_id);
            if let Some(question) = inference.question(asker, topic, self.ty) {
                inference.remember(question, witness);
            }
            return Some(witness);
        }
        next.truncate(self.start);
        // A budget that has run out stays spent.
        if inference.spent() <= self.budget.types {
            inference.rewind(self.checkpoint);
        } else {
            inference.give_up();
        }
        None
    }
}

/// What a witness's part has to be equal to.
#[derive(Clone, Copy)]
pub(crate) struct Wanted {
    ty: Ty,
    /// Whether types that name a witness may differ.
    is_lenient: bool,
}

/// A part of an impl that doesn't have its witnesses yet.
#[derive(Drop)]
pub(crate) struct Unchosen<'a> {
    pub(crate) item: &'a Item,
    pub(crate) index: u32,
    pub(crate) arguments: SmallVec<Ty>,
    /// The `nesting` of the solver to make.
    pub(crate) nesting: u32,
}

impl Unchosen<'_> {
    /// The witness that the impl's own solver chose, at these arguments.
    pub(super) fn instance(
        &self,
        scratch: &Inference,
        witness: Option<Ty>,
        inference: &mut Inference,
        next: &mut Vec<Goal>,
    ) -> Option<Ty>
        requires witness { HasAny scratch.now.table witness }
        requires arguments { HasAll inference.old.table self.now.arguments }
        ensures known { AddsFrom inference.old.table inference.new.table scratch.now.table }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { HasAny inference.new.table result }
    {
        let mut table = Table::new();
        let copy = scratch.copy_into(&mut table, witness?);
        Some(inference.instantiate_within(&table, copy, self.arguments.as_slice(), next))
    }
}

impl Wanted {
    pub(crate) fn new(ty: Ty, is_lenient: bool) -> Self
        ensures { result.ty ≡ ty }
    {
        Wanted { ty, is_lenient }
    }

    pub(crate) fn settle(self, inference: &mut Inference, part: Option<Ty>) -> Progress
        requires { Has inference.old.table self.ty × HasAny inference.old.table part }
        ensures { inference.new.table ≡ inference.old.table }
    {
        let Some(part) = part else {
            return Progress::Failed;
        };
        progress_if(
            inference.unify(self.ty, part)
                || (self.is_lenient
                    && (names_a_witness(inference, self.ty) || names_a_witness(inference, part))),
        )
    }

    pub(crate) fn settle_or_wait<'a>(
        self,
        inference: &mut Inference,
        part: Option<PartOfImpl<'a>>,
    ) -> SolvingPart<'a>
        requires wanted { Has inference.old.table self.ty }
        requires part { (items : _) × IfSome part (IsPart items inference.old.table) }
        ensures table { inference.new.table ≡ inference.old.table }
        ensures has {
            (items : _)
            → IfSome part (IsPart items inference.old.table)
            → IfNeeds result (CanNest items inference.new.table)
        }
    {
        match part {
            Some(Outcome::Needs(unchosen)) => Outcome::Needs((self, unchosen)),
            Some(Outcome::Ready(part)) => Outcome::Ready(self.settle(inference, Some(part))),
            None => Outcome::Ready(Progress::Failed),
        }
    }
}
