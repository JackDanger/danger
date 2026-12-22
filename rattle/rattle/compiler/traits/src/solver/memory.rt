// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Using what an earlier search found for the same entry.

ghost { from Rattle.traits.specs.Pending use IsSolving };
ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.traits.types use solver-memory-Recalled as Recalled };
ghost { from Rattle.types.specs.Closure.Closed use parameters_at };
ghost { from Rattle.types.specs.Known use IsTrait };
ghost { from Rattle.types.specs.Ranges use AddsGoals, HasGoal };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from RattleLemmas.Options use IfSome };

use super::pending::{Holding, Outcome, Remembered, Solving, Subgoals, Trial};
use super::rivals::has_bounds;
use super::{Budget, Found, Progress, Solver, progress_if};
use crate::Pretense;
use crate::bounds::{arguments_of, open};
use base::ItemId;
use types::proved::Inference;
use types::{Asker, Goal, Head, Question, Survey, Topic, Ty, UnknownKind};

/// What memory has for a goal.
#[derive(Clone, Copy)]
pub(super) enum Recalled {
    Settled(Progress),
    /// The impl for a bound, which may still fix its associated types.
    Impl(Ty),
    /// It has nothing yet. It keeps the answer if finding it takes subgoals, and all are solved.
    New,
    /// Its witness is known, so it can only keep that the impl's bounds hold.
    Written,
    Unsuitable,
}

impl Solver<'_> {
    /// For a solver with the same assumptions, which mustn't share this one's answers.
    pub(crate) fn another_asker(&self, inference: &mut Inference) -> Option<Asker>
        ensures { inference.new ≡ inference.old }
    {
        self.asker?;
        Some(inference.new_asker())
    }

    /// For a caller that is about to require the trait of a candidate with no unknown. A witness that
    /// leaves no goal stays for that goal to recall, and this says whether there is one.
    pub fn find_ahead(&self, inference: &mut Inference, trait_id: ItemId, ty: Ty) -> bool
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table ty }
        requires is_trait { IsTrait self.now.items.now trait_id }
        ensures { Continues self.now inference.old inference.new }
    {
        // A trait's last parameter is its witness.
        if self.items.known(trait_id).generics().parameters().len() > 2
            || inference.survey(ty, self.items.limits()) != Survey::Known
        {
            return false;
        }
        let (checkpoint, mut goals) = (inference.checkpoint(), inference.take_goals());
        let budget = Budget::new(self.items, inference);
        let at_once = self.find_at_once(Some(budget), inference, trait_id, ty, &mut goals);
        inference.return_goals(goals);
        if at_once.is_some() {
            return true;
        }
        inference.rewind(checkpoint);
        let is_whole = self.solves_whole(inference, trait_id, ty);
        if !is_whole {
            inference.rewind(checkpoint);
        }
        is_whole
    }

    fn solves_whole(&self, inference: &mut Inference, trait_id: ItemId, ty: Ty) -> bool
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table ty }
        requires is_trait { IsTrait self.now.items.now trait_id }
        requires few { parameters_at self.now.items.now trait_id ≤ 2 }
        ensures { Continues self.now inference.old inference.new }
    {
        let head = Head::Bound {
            trait_id,
            binds: 0,
            has_self: true,
        };
        let bound = inference.make(head, &[], &[ty]);
        let witness = inference.fresh(UnknownKind::Any);
        let mut stuck = inference.take_goals();
        let progress = self.solve(inference, Goal::Holds { bound, witness }, &mut stuck);
        let is_whole = progress == Progress::Solved && stuck.is_empty();
        inference.return_goals(stuck);
        is_whole
    }

    /// What `Trial::end` would give, if that is known. A witness that took subgoals fails a trial.
    #[inline]
    pub(super) fn recall_trial(
        &self,
        inference: &mut Inference,
        trial: &Trial,
    ) -> Option<Option<Ty>>
        ensures same { inference.new ≡ inference.old }
        ensures has { IfSome result (HasAny inference.new.table) }
    {
        let at_once = Topic::WitnessAtOnce(trial.trait_id);
        let question = inference.question(self.asker, at_once, trial.ty)?;
        if let Some(witness) = inference.recall(question) {
            return Some(Some(witness));
        }
        if inference.is_answered(question.on(Topic::WitnessByGoals(trial.trait_id))) {
            return Some(None);
        }
        None
    }

    #[inline]
    pub(super) fn recall_goal(&self, inference: &mut Inference, goal: Goal) -> Recalled
        requires { HasGoal inference.old.table goal }
        ensures table { inference.new.table ≡ inference.old.table }
        ensures has { (ty : _) → result ≡ Recalled.Impl ty → Has inference.new.table ty }
    {
        let (Goal::Holds {
            witness: sought,
            ..
        }
        | Goal::Part { ty: sought, .. }) = goal;
        if self.bounds_in(inference, goal).is_some() {
            return Recalled::Written;
        }
        // A known type would guide the search, and its lifetimes may differ from the answer's.
        if inference.unknown_kind(sought) != Some(UnknownKind::Any)
            || self.is_held(inference, sought)
        {
            return Recalled::Unsuitable;
        }
        let Some(question) = self.question_in(inference, goal) else {
            return Recalled::Unsuitable;
        };
        match inference.recall(question) {
            Some(answer) if answer == question.about() && matches!(goal, Goal::Holds { .. }) => {
                Recalled::Settled(Progress::Stuck)
            }
            Some(answer) if is_more_than_self(inference, goal) => Recalled::Impl(answer),
            Some(answer) => Recalled::Settled(progress_if(inference.unify(sought, answer))),
            None => Recalled::New,
        }
    }

    #[inline]
    pub(super) fn remember_goal(
        &self,
        inference: &mut Inference,
        subgoals: Subgoals,
        progress: Progress,
        goal_count: usize,
    )
        ensures { inference.new ≡ inference.old }
    {
        if let Remembered::Bounds(goal) = subgoals.remembered
            && progress == Progress::Solved
            && goal_count == subgoals.start
            && let Some(question) = self.bounds_in(inference, goal)
        {
            inference.remember(question, question.about());
        }
        if let Remembered::Answer(goal) = subgoals.remembered
            && progress == Progress::Solved
            && let Some(question) = self.question_in(inference, goal)
        {
            let (Goal::Holds { witness: found, .. } | Goal::Part { ty: found, .. }) = goal;
            if goal_count != subgoals.start {
                // A pretense leaves known types undecided. Such a bound's answer is its own subject.
                if !matches!(self.pretense, Pretense::Nothing | Pretense::OtherCrates)
                    && matches!(goal, Goal::Holds { .. })
                {
                    inference.remember(question, question.about());
                }
                return;
            }
            // What a bound fixes might have chosen among the assumptions.
            if !is_more_than_self(inference, goal)
                || (inference.table().has(found) && matches!(inference.head(found), Head::Impl(_)))
            {
                inference.remember(question, found);
            }
        }
    }

    /// A witness may have a part in many places, and that part's impl needs the same in each.
    pub(crate) fn recalls_bounds(&self, inference: &mut Inference, witness: Ty) -> bool
        ensures { inference.new ≡ inference.old }
    {
        let question = inference.question(self.asker, Topic::BoundsOfImpl, witness);
        question.is_some_and(|it| inference.is_answered(it))
    }

    fn bounds_in(&self, inference: &mut Inference, goal: Goal) -> Option<Question>
        ensures { inference.new ≡ inference.old }
    {
        if let Goal::Holds { witness, .. } = goal
            && inference.table().has(witness)
            && let (Head::Impl(_), &[_, ..]) = inference.node(witness)
        {
            return inference.question(self.asker, Topic::BoundsOfImpl, witness);
        }
        None
    }

    /// Whether a bound fixes a witness, or a type that holds one, which its search may then take.
    fn may_choose_witness(&self, inference: &Inference, trait_id: ItemId, bound: Ty) -> bool
        requires { Has inference.now.table bound }
    {
        for &child in inference.children(bound) {
            if matches!(inference.head(child), Head::Binding(_))
                && (self.fixes_witness(inference, trait_id, child)
                    || inference.any_part(child, |part| self.holds_witness(inference, part)))
            {
                return true;
            }
        }
        false
    }

    fn fixes_witness(&self, inference: &Inference, trait_id: ItemId, binding: Ty) -> bool {
        let (mut owner, mut value) = (trait_id, binding);
        while inference.table().has(value)
            && let (Head::Binding(index), &[inner, ..]) = inference.node(value)
        {
            let Some(of_part) = self.trait_at(owner, index) else {
                return false;
            };
            (owner, value) = (of_part, inner);
        }
        true
    }

    fn trait_at(&self, owner: ItemId, index: u32) -> Option<ItemId> {
        let item = self.items.find(owner)?;
        if let types::ItemKind::Trait(it) = item.kind()
            && let Some(&types::Part::Witness(bound)) = it.parts().get(index as usize)
            && item.own_table().has(bound)
        {
            return crate::bounds::trait_in(item.own_table().head_at(bound));
        }
        None
    }

    fn holds_witness(&self, inference: &Inference, ty: Ty) -> bool {
        if inference.table().has(ty)
            && let (Head::Named(id), &[_, ..]) = inference.node(ty)
            && let Some(item) = self.items.find(id)
        {
            return has_bounds(item);
        }
        false
    }

    fn question_in(&self, inference: &mut Inference, goal: Goal) -> Option<Question>
        ensures { inference.new ≡ inference.old }
    {
        match goal {
            Goal::Part { witness, index, .. } => {
                // The answer may include the witness. An unknown that stands for it would hide its
                // lifetimes from a `for<..>`, so the two can't share an answer.
                if inference.table().has(witness) && inference.resolve(witness) == witness {
                    return inference.question(self.asker, Topic::Part(index), witness);
                }
                None
            }
            Goal::Holds { bound, .. } => {
                if !inference.table().has(bound) {
                    return None;
                }
                // The search for such a bound reads only its trait and its arguments.
                let Head::Bound {
                    trait_id,
                    binds: 0,
                    ..
                } = inference.head(bound)
                else {
                    return None;
                };
                let (subject, other) = match arguments_of(inference, bound) {
                    &[subject] => (subject, subject),
                    &[subject, other] => (subject, other),
                    _ => return None,
                };
                let topic = if is_more_than_self(inference, goal) {
                    if self.may_choose_witness(inference, trait_id, bound) {
                        return None;
                    }
                    Topic::ImplAt(trait_id, inference.settled(other)?)
                } else {
                    Topic::WitnessByGoals(trait_id)
                };
                inference.question(self.asker, topic, subject)
            }
        }
    }
}

impl<'a> Solver<'a> {
    /// Goes on from the impl that `recall_goal` gave.
    pub(super) fn settle_recalled(
        &self,
        budget: Budget,
        inference: &mut Inference,
        goal: Goal,
        found: Ty,
        stack: &mut Vec<Goal>,
    ) -> Solving<'a>
        requires ready { IsReady self.now inference.old }
        requires has { HasGoal inference.old.table goal × Has inference.old.table found }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table stack.old stack.new }
        ensures has {
            IsSolving self.now inference.new (length stack.old) stack.new result
        }
    {
        let Goal::Holds { bound, witness } = goal else {
            return Outcome::Ready(Progress::Stuck);
        };
        let subgoals = Subgoals {
            budget,
            start: stack.len(),
            remembered: Remembered::Nothing,
        };
        let holding = Holding {
            bound: open(inference, bound),
            witness,
        };
        let progress = self.settle_bound(inference, holding, Found::Witness(found), stack);
        subgoals.after(progress, stack)
    }
}

fn is_more_than_self(inference: &Inference, goal: Goal) -> bool {
    matches!(goal, Goal::Holds { bound, .. }
        if inference.table().has(bound) && inference.children(bound).len() > 1)
}
