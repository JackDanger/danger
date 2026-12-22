// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding the assumption that meets a bound, or that a witness is taken from.

ghost {
  from Rattle.traits.specs.Assumptions use
    AssumesTrait, HasAnyAssumption, HasAsked, HasAssumed, HasFound
};
ghost { from Rattle.traits.specs.Pending use IsFinding };
ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.types.specs.Known use IsTrait };
ghost { from Rattle.types.specs.Ranges use AddsGoals, HasAll, HasBoth };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from RattleLemmas.Options use IfSome };

use crate::assumed::projections::is_bare_part;
use crate::assumed::supertraits::{add_supertraits, has_supertrait};
use crate::assumed::{Assumed, add, arguments_fit, bounds_on, refers_to_unknown};
use crate::bounds::{are_alike, are_equal, as_part, may_be_alike, taken_from, trait_in};
use crate::impls::implemented;
use crate::matching::Fit;
use crate::proved::Solver;
use crate::solver::pending::{Finding, Outcome};
use crate::solver::{Asked, Found, has_self_again};
use base::{ItemId, SmallVec};
use types::proved::Inference;
use types::{Goal, Head, Part, Ty};

impl<'a> Solver<'a> {
    /// The bound by which a `dyn` has this trait's methods. In a goal, it stands in for a witness.
    pub fn dyn_bound(&self, inference: &mut Inference, object: Ty, trait_id: ItemId) -> Option<Ty>
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table object }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { HasAny inference.new.table result }
    {
        match self.dyn_bounds(inference, object, trait_id).as_slice() {
            &[only] => Some(only),
            _ => None,
        }
    }

    /// There are several if the `dyn` has the trait at different arguments.
    pub fn dyn_bounds(
        &self,
        inference: &mut Inference,
        object: Ty,
        trait_id: ItemId,
    ) -> SmallVec<Ty>
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table object }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { HasAll inference.new.table result }
    {
        let listed = SmallVec::from_slice(inference.children(object));
        let mut bounds = SmallVec::new();
        for &written in listed.as_slice() {
            let (head, children) = inference.node(written);
            let mut parts = SmallVec::from_slice(&[object]);
            parts.extend_from_slice(children);

            let bound = inference.make(head.with_self(true), &[], parts.as_slice());
            add(
                &mut bounds,
                Assumed::new(self.items(), inference, bound, bound),
            );
        }

        let mut goals = inference.take_goals();
        add_supertraits(self.items(), inference, &mut bounds, &mut goals);
        let mut found = SmallVec::new();
        if !self.solve_fully(inference, goals) {
            return found;
        }

        for it in bounds.as_slice() {
            let is_repeat =
                matches!(found.as_slice().first(), Some(&first) if arguments_fit(inference, first, it.bound) == Fit::Yes);
            if it.trait_id == trait_id
                && !is_repeat
                && !has_self_again(inference, it.bound, it.witness)
            {
                found.push(it.bound);
            }
        }
        found
    }

    /// The bound that a parameter, a part of one or a `dyn`'s stand-in is a witness of.
    pub(crate) fn assumed_by(
        &self,
        inference: &mut Inference,
        witness: Ty,
        goals: &mut Vec<Goal>,
    ) -> Option<Assumed>
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table witness }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table goals.old goals.new }
        ensures has { HasAnyAssumption inference.new.table result }
        ensures is_trait { AssumesTrait self.now.items.now result }
    {
        let (mut start, mut route) = (witness, SmallVec::new());
        let known = loop {
            if let Some(assumed) = self.assumed_with(inference, start) {
                break Some(assumed);
            }
            let Some((_, owner)) = taken_from(inference, start) else {
                break None;
            };
            route.push(start);
            start = owner;
        };
        let mut found = match known {
            Some(it) => it,
            None => self.assumed_as_whole(inference, start, witness, goals)?,
        };

        // Answers are remembered by table entry, so `part` replaces the copy of it that was just made.
        let mut is_same = matches!(inference.head(start), Head::Parameter(_));
        while let Some(part) = route.pop() {
            is_same &= is_bare_part(inference, part);
            found = found.shown_by_part(self.items(), inference, part, is_same, goals)?;
        }
        Some(found)
    }

    /// `whole` is a `dyn`'s stand-in, or an impl of a returned `impl Trait` that `witness` takes a family of.
    fn assumed_as_whole(
        &self,
        inference: &mut Inference,
        whole: Ty,
        witness: Ty,
        goals: &mut Vec<Goal>,
    ) -> Option<Assumed>
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table whole }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table goals.old goals.new }
        ensures has { HasAnyAssumption inference.new.table result }
        ensures is_trait { AssumesTrait self.now.items.now result }
    {
        let Head::Impl(id) = inference.head(whole) else {
            return Assumed::new(self.items(), inference, whole, whole);
        };
        let item = self.items().known(id);
        if whole == witness || !item.is_hidden() {
            return None;
        }

        let (_, header) = implemented(item)?;
        let arguments = SmallVec::from_slice(inference.children(whole));
        let bound = inference.instantiate_counting(item, header, arguments.as_slice(), goals);
        Assumed::new(self.items(), inference, bound, whole)
    }

    fn assumed_with(&self, inference: &Inference, witness: Ty) -> Option<Assumed>
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table witness }
        ensures has { HasAnyAssumption inference.now.table result }
        ensures is_trait { AssumesTrait self.now.items.now result }
    {
        let head = inference.head(witness);
        for &it in self.assumed() {
            if may_be_alike(inference.head(it.witness), head)
                && are_equal(inference, it.witness, witness)
            {
                return Some(it);
            }
        }
        None
    }

    /// An assumption about a parameter bears on no other type, so there is seldom a choice.
    #[inline]
    pub(crate) fn find_assumed(
        &self,
        inference: &mut Inference,
        asked: &Asked,
        head: Head,
        goals: &mut Vec<Goal>,
    ) -> Finding<'a>
        requires ready { IsReady self.now inference.old }
        requires asked { HasAsked inference.old.table asked.now }
        requires is_trait { IsTrait self.now.items.now asked.now.trait_id }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table goals.old goals.new }
        ensures has { IsFinding self.now inference.new goals.old goals.new result }
    {
        let mut has_choice = matches!(head, Head::Part(_) | Head::Error);
        for it in self.assumed() {
            match (it.parameter, head) {
                (None, _) => has_choice = true,
                (Some(own), Head::Parameter(index))
                    if own == index && it.trait_id == asked.trait_id => {
                    if asked.whole.is_none() && !has_choice {
                        return Outcome::Ready(Found::Witness(it.witness));
                    }
                    has_choice = true;
                }
                _ => {}
            }
        }

        if !has_choice {
            return Outcome::Ready(Found::Nothing);
        }
        let bound = asked.bound(self.items(), inference);
        self.choose_assumed(
            inference,
            asked.trait_id,
            bound,
            asked.self_ty,
            Some(*asked),
            goals,
        )
    }

    pub(crate) fn is_assumed_for(&self, inference: &Inference, witness: Ty, bound: Ty) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { HasBoth inference.now.table witness bound }
    {
        if inference.unknown_kind(witness).is_some() {
            return false;
        }
        let head = inference.head(witness);
        for it in self.assumed() {
            if may_be_alike(inference.head(it.witness), head)
                && are_equal(inference, it.witness, witness)
            {
                return trait_in(inference.head(bound)) == Some(it.trait_id)
                    && arguments_fit(inference, it.bound, bound) == Fit::Yes;
            }
        }
        false
    }

    /// Whether it assumes the trait of a type that isn't a parameter.
    pub fn assumes_of_compound(&self, trait_id: ItemId) -> bool {
        for it in self.assumed() {
            if it.trait_id == trait_id && it.parameter.is_none() {
                return true;
            }
        }
        false
    }

    pub(crate) fn may_assume(&self, inference: &Inference, trait_id: ItemId, self_ty: Ty) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table self_ty }
    {
        let head = inference.head(self_ty);
        for it in self.assumed() {
            if it.trait_id == trait_id && are_alike(inference.head(it.subject), head) {
                return true;
            }
        }

        if let Some((index, whole)) = as_part(inference, self_ty)
            && let Some(owner) = self.trait_shown_by(inference, whole)
        {
            for &(_, declared) in bounds_on(
                self.items(),
                self.items().trait_with_bounds(owner),
                index,
            ).as_slice()
            {
                if declared == trait_id || has_supertrait(self.items(), declared, trait_id) {
                    return true;
                }
            }
            return !self
                .inner_bounds(inference, whole, index, trait_id)
                .is_empty();
        }
        false
    }

    pub fn trait_shown_by(&self, inference: &Inference, witness: Ty) -> Option<ItemId>
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table witness }
        ensures { IfSome result (IsTrait self.now.items.now) }
    {
        let (mut start, mut route) = (witness, SmallVec::new());
        while let Some((index, whole)) = taken_from(inference, start) {
            route.push(index);
            start = whole;
        }

        let mut shown = self.trait_shown_by_whole(inference, start)?;
        while let Some(part) = route.pop() {
            shown = match self.items().known_trait(shown).parts().get(part as usize)? {
                Part::Witness(bound) => trait_in(
                    self.items().known(shown).table().head_at(*bound),
                )?,
                Part::Family(id) => *id,
                Part::Type(_) => return None,
            };
        }
        Some(shown)
    }

    /// For a witness that is no part of another.
    fn trait_shown_by_whole(&self, inference: &Inference, witness: Ty) -> Option<ItemId>
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table witness }
        ensures { IfSome result (IsTrait self.now.items.now) }
    {
        for it in self.assumed() {
            if inference.head(it.witness) == inference.head(witness) {
                return Some(it.trait_id);
            }
        }
        match inference.head(witness) {
            Head::Impl(id) if self.items().is_returned_impl(id) => Some(
                implemented(self.items().known(id))?.0,
            ),
            head => trait_in(head),
        }
    }
}

pub(super) fn choose(
    solver: &Solver<'_>,
    inference: &mut Inference,
    assumed: &[Assumed],
    trait_id: ItemId,
    bound: Ty,
    subject: Ty,
) -> Found
    requires ready { IsReady solver.now inference.old }
    requires assumed { HasAssumed inference.old.table assumed.now }
    requires has { HasBoth inference.old.table bound subject }
    ensures keeps { Continues solver.now inference.old inference.new }
    ensures has { HasFound inference.new.table result }
{
    let mut sole: Option<Assumed> = None;
    let mut is_unsure = false;
    let mut has_rival = false;

    for &it in assumed {
        if it.trait_id != trait_id {
            continue;
        }
        match (arguments_fit(inference, it.bound, bound), sole) {
            (Fit::Yes, _) => return Found::Witness(it.witness),
            (Fit::No, _) => has_rival = has_rival || are_equal(inference, it.subject, subject),
            _ if !are_equal(inference, it.subject, subject) => is_unsure = true,
            (_, None) => sole = Some(it),
            (_, Some(first)) => {
                is_unsure = is_unsure || arguments_fit(inference, first.bound, it.bound) != Fit::Yes
            }
        }
    }

    match sole {
        _ if is_unsure => Found::Unsure,
        Some(_) if solver.may_fit_impl(inference, trait_id, bound) => Found::Unsure,
        // `&_` could be read as a slice or a `dyn`, so a rival still counts.
        Some(_) if has_rival && refers_to_unknown(inference, bound) => Found::Unsure,
        Some(it) => it.apply(inference, bound),
        None if solver.is_contested_marker(inference, trait_id, bound) => Found::Unsure,
        None => Found::Nothing,
    }
}
