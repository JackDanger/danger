// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Choosing among the assumptions, and the bounds that a trait declares of an associated type.

ghost { from Rattle.traits.specs.Assumptions use AssumeTraits, HasAssumed };
ghost { from Rattle.traits.specs.Pending use CanAsk, CanChoose, IsFinding };
ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.types.specs.Ranges use AddsGoals, HasBoth };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };

use super::{Assumed, add, bounds_on};
use crate::assumed::lookup::choose;
use crate::assumed::supertraits::add_supertraits_toward;
use crate::bounds::as_part;
use crate::proved::Solver;
use crate::solver::pending::{Finding, Outcome, Search, Subgoals};
use crate::solver::{Asked, Found};
use base::{ItemId, SmallVec};
use types::proved::Inference;
use types::{Goal, Ty};

/// A bound on an associated type, and the bounds that are declared of that type.
#[derive(Drop)]
pub(crate) struct Declared {
    trait_id: ItemId,
    bound: Ty,
    subject: Ty,
    otherwise: Option<Asked>,
    bounds: SmallVec<Assumed>,
    clauses: Vec<Goal>,
    /// The goals for the associated types that `bounds` mention.
    subgoals: Subgoals,
}

impl Declared {
    pub(crate) fn subgoals(&self) -> Subgoals
        ensures { result ≡ self.now.subgoals }
    {
        self.subgoals
    }
}

impl<'a> Solver<'a> {
    /// A sole assumption about `Self` decides the trait's other arguments, unless an impl could fit.
    /// A search that it returns goes on to imports, impls and rules for `otherwise`.
    pub(crate) fn choose_assumed(
        &self,
        inference: &mut Inference,
        trait_id: ItemId,
        bound: Ty,
        subject: Ty,
        otherwise: Option<Asked>,
        goals: &mut Vec<Goal>,
    ) -> Finding<'a>
        requires ready { IsReady self.now inference.old }
        requires has { HasBoth inference.old.table bound subject }
        requires otherwise { IfSome otherwise (CanAsk self.now.items.now inference.old.table) }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table goals.old goals.new }
        ensures has { IsFinding self.now inference.new goals.old goals.new result }
    {
        let Some((index, whole)) = crate::bounds::as_part(inference, subject) else {
            return Outcome::Ready(choose(
                self,
                inference,
                self.assumed(),
                trait_id,
                bound,
                subject,
            ));
        };

        let mut clauses = Vec::new();
        let owner = self
            .bounds_witness(inference, whole, &mut clauses)
            .unwrap_or(whole);
        let start = goals.len();
        let bounds = self.bounds_on_part(inference, owner, index, trait_id, goals);
        Outcome::Needs(Search::Declared(Box::new(Declared {
            trait_id,
            bound,
            subject,
            otherwise,
            bounds,
            clauses,
            subgoals: Subgoals::afresh(self.items(), inference, start),
        })))
    }

    /// Goes on once the subgoals have been tried and removed.
    pub(crate) fn choose_declared(
        &self,
        inference: &mut Inference,
        mut declared: Declared,
        goals: &mut Vec<Goal>,
    ) -> Finding<'a>
        requires ready { IsReady self.now inference.old }
        requires has { CanChoose self.now.items.now inference.old.table declared }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table goals.old goals.new }
        ensures has { IsFinding self.now inference.new goals.old goals.new result }
    {
        let bounds = declared.bounds.as_slice();
        let mut all = SmallVec::from_slice(self.assumed());
        all.extend_from_slice(bounds);

        // A generic associated type has its bounds only where its `where` clauses hold.
        let (trait_id, bound) = (declared.trait_id, declared.bound);
        let found = choose(
            self,
            inference,
            all.as_slice(),
            trait_id,
            bound,
            declared.subject,
        );
        if !declared.clauses.is_empty()
            && bounds.iter().any(|it| found == Found::Witness(it.witness))
        {
            goals.append(&mut declared.clauses);
        }

        match (found, declared.otherwise) {
            (Found::Nothing, Some(asked)) => {
                let head = inference.head(asked.self_ty);
                self.find_unassumed(inference, &asked, head, goals)
            }
            _ => Outcome::Ready(found),
        }
    }

    /// What is declared of a type, if it is an associated one, with the supertraits that lead to `wanted`.
    pub(crate) fn declared_of(
        &self,
        inference: &mut Inference,
        ty: Ty,
        wanted: ItemId,
    ) -> SmallVec<Assumed>
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table ty }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { HasAssumed inference.new.table result }
    {
        let Some((index, whole)) = as_part(inference, ty) else {
            return SmallVec::new();
        };
        let owner = self
            .bounds_witness(inference, whole, &mut Vec::new())
            .unwrap_or(whole);

        let mut goals = inference.take_goals();
        let bounds = self.bounds_on_part(inference, owner, index, wanted, &mut goals);
        self.solve_fully(inference, goals);
        bounds
    }

    /// What a trait declares of its associated type. These can be endless, so they aren't kept.
    fn bounds_on_part(
        &self,
        inference: &mut Inference,
        witness: Ty,
        subject: u32,
        wanted: ItemId,
        goals: &mut Vec<Goal>,
    ) -> SmallVec<Assumed>
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table witness }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table goals.old goals.new }
        ensures has { HasAssumed inference.new.table result }
        ensures traits { AssumeTraits self.now.items.now result }
    {
        let mut bounds = SmallVec::new();
        if let Some(owner) = self.assumed_by(inference, witness, goals) {
            for &(index, _) in bounds_on(self.items(), owner.trait_id, subject).as_slice() {
                add(
                    &mut bounds,
                    owner.part(self.items(), inference, index, goals),
                );
            }
        }

        self.add_inner_bounds(inference, witness, subject, wanted, goals, &mut bounds);
        add_supertraits_toward(self.items(), inference, Some(wanted), &mut bounds, goals);
        bounds
    }

    fn add_inner_bounds(
        &self,
        inference: &mut Inference,
        witness: Ty,
        subject: u32,
        wanted: ItemId,
        goals: &mut Vec<Goal>,
        bounds: &mut SmallVec<Assumed>,
    )
        requires ready { IsReady self.now inference.old }
        requires witness { Has inference.old.table witness }
        requires has { HasAssumed inference.old.table bounds.old }
        requires traits { AssumeTraits self.now.items.now bounds.old }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table goals.old goals.new }
        ensures has { HasAssumed inference.new.table bounds.new }
        ensures traits { AssumeTraits self.now.items.now bounds.new }
    {
        let inner = self.inner_bounds(inference, witness, subject, wanted);
        for &(whole, index) in inner.as_slice() {
            if let Some(owner) = self.assumed_by(inference, whole, goals) {
                add(bounds, owner.part(self.items(), inference, index, goals));
            }
        }
    }
}
