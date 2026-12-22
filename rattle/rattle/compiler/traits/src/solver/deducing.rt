// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Setting the unknowns of a bound that is stuck, from the only impl or assumption that could meet it.
//!
//! This only unifies types, as an annotation would. The solver then finds the witness as usual.

ghost { from Rattle.traits.specs.Assumptions use HasAsked, HasAssumed, HasAssumption };
ghost { from Rattle.traits.specs.Pending use CanAsk };
ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.types.specs.Known use AddsNothing, IsIn, IsTrait };
ghost { from Rattle.types.specs.Ranges use HasBoth, HasGoal, HasGoals };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };

use super::{Asked, Found, Progress, Solver};
use crate::Pretense;
use crate::assumed::{Assumed, arguments_fit, refers_to_unknown};
use crate::bounds::{as_bound, open, trait_in, with_fresh_unknowns};
use crate::impls::{candidate, of_trait};
use crate::matching::Fit;
use crate::named::impl_fit;
use crate::operators::may_be_left_out;
use crate::probing::has_parameter;
use base::{ItemId, SmallVec};
use types::proved::Inference;
use types::{Goal, Head, Item, LangItem, Parameter, Part, Sort, Survey, Table, Ty, UnknownKind};

impl Solver<'_> {
    /// If just one impl or assumption could meet the bound, makes the bound fit it. So no other
    /// choice of types could work. Returns whether that set an unknown.
    pub fn deduce(&self, inference: &mut Inference, written: Ty) -> bool
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table written }
        ensures { Continues self.now inference.old inference.new }
    {
        let Some((trait_id, subject)) = as_bound(inference, written) else {
            return false;
        };
        if !self.can_count_ways(inference, trait_id, written, subject) {
            return false;
        }

        let bound = open(inference, written);
        let asked = ask(inference, trait_id, bound);
        let impls = self.possible_impls(inference, &asked);
        if impls.len() > 1
            || self.may_lack_impl(inference, &asked)
            || self.waits_for_unsized(inference, &asked)
        {
            return false;
        }

        let assumed = self.fitting_assumptions(inference, trait_id, bound, asked.self_ty);
        match (impls.as_slice().first(), assumed.as_slice()) {
            (Some(&only), &[]) => self.fit_to_impl(inference, &asked, only),
            (None, &[only]) => fit_to_assumption(inference, bound, only),
            _ => false,
        }
    }

    /// If just one assumption fits the bound, makes the bound fit it, whatever impls there are.
    /// That is a guess, so call this only while nothing else has heard of the bound's unknowns.
    pub fn follow_assumption(&self, inference: &mut Inference, bound: Ty)
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table bound }
        ensures { Continues self.now inference.old inference.new }
    {
        let Some((trait_id, subject)) = as_bound(inference, bound) else {
            return;
        };
        if inference.has_unknown(subject)
            || !self.can_count_ways(inference, trait_id, bound, subject)
        {
            return;
        }

        let assumed = self.fitting_assumptions(inference, trait_id, bound, subject);
        if let &[only] = assumed.as_slice()
            && has_parameter(inference, only.bound())
        {
            fit_to_assumption(inference, bound, only);
        }
    }

    /// The trait that declares this member, if no other bound on either could set an unknown.
    pub fn sole_deciding_trait(&self, member: &Item) -> Option<ItemId>
        requires { IsIn self.now.items.now member.now }
        ensures { IfSome result (IsTrait self.now.items.now) }
    {
        let mut found = None;
        for parameter in member.generics().parameters() {
            if let &Parameter::Witness(bound) = parameter
                && !is_plain(member.table(), bound)
            {
                if found.is_some() {
                    return None;
                }
                found = trait_in(member.table().head_at(bound));
            }
        }

        let trait_id = found?;
        if !self.items.has(trait_id, Sort::Trait) || trait_id.child(member.name()) != member.id() {
            return None;
        }
        for part in self.items.known_trait(trait_id).parts() {
            if let &Part::Witness(bound) = part
                && !is_plain(self.items.known(trait_id).table(), bound)
            {
                return None;
            }
        }
        Some(trait_id)
    }

    /// A rule or an import would be one more way to meet the bound. So might a slice or a `dyn`,
    /// which a reader could take `&_` or `Box<_>` to hold.
    #[inline]
    fn can_count_ways(
        &self,
        inference: &Inference,
        trait_id: ItemId,
        bound: Ty,
        self_ty: Ty,
    ) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { HasBoth inference.now.table bound self_ty }
    {
        inference.unknown_kind(self_ty) != Some(UnknownKind::Any)
            && self.impls.rule(trait_id).is_none()
            && inference.survey(bound, self.items.limits()) == Survey::HasUnknown
            && !self.is_overridden(inference, trait_id, self_ty)
            && (self.has_one_way(inference, trait_id, self_ty)
                || (!refers_to_unknown(inference, bound)
                    && !inference.any_part(bound, |part| self.may_be_other_form(inference, part))))
    }

    /// Whether a struct or an enum has just one impl of the trait, whatever its arguments are.
    fn has_one_way(&self, inference: &Inference, trait_id: ItemId, self_ty: Ty) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table self_ty }
    {
        for it in self.assumed() {
            if it.trait_id() == trait_id
                && inference.head(it.subject()) == inference.head(self_ty)
            {
                return false;
            }
        }
        let head = inference.head(self_ty);
        matches!(head, Head::Named(_))
            && of_trait(self.items, self.impls.for_head(trait_id, head), trait_id, 2).len() == 1
            && !self.impls.has_blanket(self.items, trait_id)
            && self.impls.fallback(trait_id).is_none()
            && !self.may_be_other_form(inference, self_ty)
    }

    /// Whether this could be sugar for another item, once its argument is known.
    fn may_be_other_form(&self, inference: &Inference, ty: Ty) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table ty }
    {
        let (Head::Named(id), Some(&argument)) = (
            inference.head(ty),
            inference.children(ty).first(),
        ) else {
            return false;
        };
        inference.unknown_kind(argument) == Some(UnknownKind::Any)
            && self.items.known_definition(id).dyn_form().is_some()
    }

    /// It stops at the second.
    fn possible_impls(&self, inference: &mut Inference, asked: &Asked) -> SmallVec<ItemId>
        requires ready { IsReady self.now inference.old }
        requires asked { CanAsk self.now.items.now inference.old.table asked.now }
        ensures { Continues self.now inference.old inference.new }
    {
        let mut found = SmallVec::new();
        let mut room = Vec::new();
        let for_head = self
            .impls
            .for_bound(inference, asked, inference.head(asked.self_ty), &mut room);
        for &id in for_head.iter().chain(self.impls.blanket(asked.trait_id)) {
            if self.could_meet(inference, asked, id) {
                found.push(id);
            }
            if found.len() > 1 {
                return found;
            }
        }

        if let Some(fallback) = self.impls.fallback(asked.trait_id)
            && let Some(item) = fallback.item(self.items)
            && !self.hides_fallback(inference, asked, found.as_slice())
            && self.could_meet(inference, asked, item.id())
        {
            found.push(item.id());
        }
        found
    }

    /// The fallback for an order compares a type only with itself, which a written impl may do already.
    fn hides_fallback(&self, inference: &mut Inference, asked: &Asked, impls: &[ItemId]) -> bool
        requires ready { IsReady self.now inference.old }
        requires asked { CanAsk self.now.items.now inference.old.table asked.now }
        ensures { Continues self.now inference.old inference.new }
    {
        let trait_id = asked.trait_id;
        if self.items.lang(LangItem::LoosePartialOrd) != Some(trait_id) {
            return false;
        }
        let &[only] = impls else {
            return false;
        };
        let Some((item, _)) = candidate(self.items, only, trait_id) else {
            return false;
        };
        let bound = inference.bound(self.items(), trait_id, &[asked.self_ty, asked.self_ty]);
        let with_itself = ask(inference, trait_id, bound);
        impl_fit(inference, item, &with_itself, &mut SmallVec::new()) == Fit::Yes
    }

    /// Whether the impl's header could fit, and none of its own bounds would then fail.
    fn could_meet(&self, inference: &mut Inference, asked: &Asked, id: ItemId) -> bool
        requires ready { IsReady self.now inference.old }
        requires asked { CanAsk self.now.items.now inference.old.table asked.now }
        ensures { Continues self.now inference.old inference.new }
    {
        let Some((item, _)) = candidate(self.items, id, asked.trait_id) else {
            return false;
        };
        if impl_fit(inference, item, asked, &mut SmallVec::new()) == Fit::No {
            return false;
        }
        if item.generics().parameters().is_empty() {
            return true;
        }

        let checkpoint = inference.checkpoint();
        let may_hold = self.holds_of_copy(inference, asked, item);
        inference.rewind(checkpoint);
        may_hold
    }

    /// The same, for a copy of the bound with other unknowns, which it may set.
    fn holds_of_copy(&self, inference: &mut Inference, asked: &Asked, item: &Item) -> bool
        requires ready { IsReady self.now inference.old }
        requires asked { CanAsk self.now.items.now inference.old.table asked.now }
        requires item { IsIn self.now.items.now item.now }
        ensures { Continues self.now inference.old inference.new }
    {
        let whole = asked.bound(self.items(), inference);
        let bound = with_fresh_unknowns(inference, whole);
        let (copy, mut goals) = (ask(inference, asked.trait_id, bound), Vec::new());
        if self.infer_from_impl(inference, item, &copy, &mut goals) == Found::Nothing {
            return false;
        }

        // One bound may decide another's subject, as in `F: Fn(A), A: Copy`.
        let searched = without_held(inference, bound, &goals);
        let lenient = self.pretending(Pretense::AnyLibraryImpl, inference);
        lenient.solve_all(inference, searched) != Progress::Failed
    }

    /// Whether an impl that core may gain could meet the bound too.
    fn may_lack_impl(&self, inference: &mut Inference, asked: &Asked) -> bool
        requires ready { IsReady self.now inference.old }
        requires asked { CanAsk self.now.items.now inference.old.table asked.now }
        ensures { Continues self.now inference.old inference.new }
    {
        match self.items.known(asked.trait_id).lang() {
            None => false,
            Some(LangItem::TryFrom) => {
                let (Some(trait_id), Some(bound)) = (
                    self.items.known_lang(LangItem::From),
                    asked.whole,
                ) else {
                    return true;
                };
                let arguments = [asked.self_ty, inference.child(bound, 1)];
                let from = inference.bound(self.items(), trait_id, &arguments);
                self.attempt(inference, from) != Progress::Failed
            }
            Some(lang) => may_be_left_out(inference, lang, asked),
        }
    }

    /// One that repeats the first is left out.
    fn fitting_assumptions(
        &self,
        inference: &mut Inference,
        trait_id: ItemId,
        bound: Ty,
        subject: Ty,
    ) -> SmallVec<Assumed>
        requires ready { IsReady self.now inference.old }
        requires has { HasBoth inference.old.table bound subject }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { HasAssumed inference.new.table result }
    {
        let mut all = self.declared_of(inference, subject, trait_id);
        all.extend_from_slice(self.assumed());

        let mut found = SmallVec::new();
        for &it in all.as_slice() {
            if it.trait_id() == trait_id {
                add_if_fitting(inference, &mut found, it, bound);
            }
        }
        found
    }

    fn fit_to_impl(&self, inference: &mut Inference, asked: &Asked, id: ItemId) -> bool
        requires ready { IsReady self.now inference.old }
        requires asked { CanAsk self.now.items.now inference.old.table asked.now }
        ensures { Continues self.now inference.old inference.new }
    {
        let Some((item, _)) = candidate(self.items, id, asked.trait_id) else {
            return false;
        };
        let fit = impl_fit(inference, item, asked, &mut SmallVec::new());
        matches!(fit, Fit::IfNumbers | Fit::Maybe)
            && self.infer_from_impl(inference, item, asked, &mut Vec::new()) != Found::Nothing
    }
}

fn ask(inference: &Inference, trait_id: ItemId, bound: Ty) -> Asked
    requires { Has inference.now.table bound }
    ensures { HasAsked inference.now.table result × (result.trait_id ≡ trait_id) }
{
    Asked {
        trait_id,
        self_ty: inference.child(bound, 0),
        whole: Some(bound),
        at_once: None,
    }
}

/// A witness that a type in `outer` holds may be a named impl, which no search would find.
fn without_held(inference: &Inference, outer: Ty, goals: &[Goal]) -> Vec<Goal>
    requires has { Has inference.now.table outer }
    requires goals { HasGoals inference.now.table goals.now }
    ensures { HasGoals inference.now.table result }
{
    let mut others = Vec::new();
    for &goal in goals {
        if !is_held_by(inference, outer, goal) {
            others.push(goal);
        }
    }
    others
}

fn is_held_by(inference: &Inference, outer: Ty, goal: Goal) -> bool
    requires has { Has inference.now.table outer }
    requires goal { HasGoal inference.now.table goal }
{
    matches!(goal, Goal::Holds { witness, .. } if inference.contains(outer, inference.head(witness)))
}

fn add_if_fitting(inference: &Inference, found: &mut SmallVec<Assumed>, assumed: Assumed, bound: Ty)
    requires has { Has inference.now.table bound }
    requires assumed { HasAssumption inference.now.table assumed }
    requires found { HasAssumed inference.now.table found.old }
    ensures { HasAssumed inference.now.table found.new }
{
    let is_repeat = match found.as_slice().first() {
        Some(first) => arguments_fit(inference, first.bound(), assumed.bound()) == Fit::Yes,
        None => false,
    };
    if !is_repeat && arguments_fit(inference, assumed.bound(), bound) != Fit::No {
        found.push(assumed);
    }
}

fn fit_to_assumption(inference: &mut Inference, bound: Ty, assumed: Assumed) -> bool
    requires has { Has inference.old.table bound }
    requires assumed { HasAssumption inference.old.table assumed }
    ensures { AddsNothing inference.old.table inference.new.table }
{
    arguments_fit(inference, assumed.bound(), bound) != Fit::Yes
        && assumed.apply(inference, bound) != Found::Nothing
}

/// Whether it is `T: Trait` or `T::Item: Trait`, with no arguments.
fn is_plain(table: &Table, bound: Ty) -> bool
    requires { Has table.now bound }
{
    matches!(table.children_at(bound), &[subject] if matches!(table.head_at(subject), Head::Parameter(_) | Head::Part(_)))
}
