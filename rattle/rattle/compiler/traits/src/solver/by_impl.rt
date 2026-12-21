// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding a witness among a trait's default impls.

ghost { from Rattle.traits.specs.Assumptions use HasAsked, HasFound };
ghost {
  from Rattle.traits.specs.Pending use
    CanSupply, CanUse, HasNext, IsAdvanced, IsBuilt, IsFinding, StopsAt, Supplies
};
ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.traits.types use solver-pending-Building as Building };
ghost { from Rattle.types.specs.Closure.Closed use HasGenerics };
ghost { from Rattle.types.specs.Known use AddsNothing, IsImplIn, IsIn, IsTrait };
ghost { from Rattle.types.specs.Ranges use AddsGoals, HasAll, HasIndexed };
ghost { from Rattle.types.specs.Table use Has, HasAny };

use super::pending::{Advanced, Building, Finding, Outcome, Trial};
use super::{Asked, Budget, Found, Solver};
use crate::Pretense;
use crate::bounds::{arguments_of, impl_witness, on_parameter};
use crate::built_in::{Rule, may_have_impl};
use crate::impls::{ANY_FUNCTION, candidate, header_for};
use crate::matching::{Fit, Matched, match_header, matched_by};
use base::{ItemId, SmallVec, checked};
use types::proved::Inference;
use types::{Goal, Head, Item, ItemKind, LangItem, Parameter, Ty, UnknownKind};
use walk::Preorder;

/// An impl that fits, and its arguments so far.
#[derive(Drop)]
pub(crate) struct Using<'a> {
    at_once: Option<Budget>,
    parameters: Parameters<'a>,
    arguments: SmallVec<Ty>,
}

/// Gives an argument to each of an item's parameters in turn.
#[derive(Drop)]
struct Parameters<'a> {
    item: &'a Item,
    matched: Matched,
    next: usize,
    /// The first parameter whose bound needs a goal, or else the number of parameters.
    first_unsolved: usize,
}

impl<'a> Parameters<'a> {
    fn new(item: &'a Item, matched: Matched) -> Self
        ensures { (result.item.now ≡ item.now) × (result.matched ≡ matched) × (result.next ≡ 0) }
    {
        Parameters {
            item,
            matched,
            next: 0,
            first_unsolved: item.generics().parameters().len(),
        }
    }

    /// Stops at a witness that might be found at once, and gives its bound. `supply` comes next.
    fn advance(
        &mut self,
        inference: &mut Inference,
        arguments: &mut SmallVec<Ty>,
    ) -> Option<(ItemId, Ty)>
        requires item { HasGenerics self.old.item.now }
        requires has { CanSupply inference.old.table self.old arguments.old }
        ensures keeps { AddsNothing inference.old.table inference.new.table }
        ensures supplies {
            Supplies inference.new.table self.old arguments.old self.new arguments.new
        }
        ensures stops { StopsAt inference.new.table self.new result }
    {
        let item = self.item;
        while let Some(parameter) = item.generics().parameters().get(self.next) {
            let known = matched_by(&self.matched, checked::to_u32(self.next));
            if let &Parameter::Witness(declared) = parameter
                && self.next < self.first_unsolved
            {
                if known.is_none()
                    && let Some(bound) = on_parameter(item.table(), declared, arguments.as_slice())
                {
                    return Some(bound);
                }
                self.first_unsolved = self.next;
            }
            self.add(inference, known, arguments);
        }
        None
    }

    /// Takes the witness that `advance` stopped at, if it was found.
    fn supply(&mut self, inference: &mut Inference, found: Option<Ty>, arguments: &mut SmallVec<Ty>)
        requires has { CanSupply inference.old.table self.old arguments.old }
        requires left { HasNext self.old }
        requires found { HasAny inference.old.table found }
        ensures keeps { AddsNothing inference.old.table inference.new.table }
        ensures supplies {
            Supplies inference.new.table self.old arguments.old self.new arguments.new
        }
    {
        if found.is_none() {
            self.first_unsolved = self.next;
        }
        self.add(inference, found, arguments);
    }

    fn add(&mut self, inference: &mut Inference, known: Option<Ty>, arguments: &mut SmallVec<Ty>)
        requires has { CanSupply inference.old.table self.old arguments.old }
        requires left { HasNext self.old }
        requires known { HasAny inference.old.table known }
        ensures keeps { AddsNothing inference.old.table inference.new.table }
        ensures supplies {
            Supplies inference.new.table self.old arguments.old self.new arguments.new
        }
    {
        arguments.push(match known {
            Some(ty) => ty,
            None => inference.fresh(UnknownKind::Any),
        });
        self.next += 1;
    }
}

impl<'a> Solver<'a> {
    /// Whether the type may have an impl of a trait with one argument, at another type than itself.
    pub fn has_mixed_impl(
        &self,
        inference: &Inference,
        trait_id: ItemId,
        self_ty: Ty,
        counts_library: bool,
    ) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table self_ty }
    {
        let for_head = self.impls.for_head(trait_id, inference.head(self_ty));
        for &id in for_head.iter().chain(self.impls.blanket(trait_id)) {
            let Some((item, header)) = candidate(self.items, id, trait_id) else {
                continue;
            };
            let sides = item.table().children_at(header);
            if sides.get(0) == sides.get(1) || !counts_library && self.is_in_library(id) {
                continue;
            }

            let matched = &mut SmallVec::new();
            if match_header(inference, item.table(), header, self_ty, None, matched).0 != Fit::No {
                return true;
            }
        }
        false
    }

    fn has_uncloned_parameter(&self, inference: &Inference, clone: ItemId, ty: Ty) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table ty }
    {
        let mut walk = Preorder::new(ty);
        while let Some(part) = walk.next() {
            if !matches!(inference.head(part), Head::Parameter(_) | Head::Part(_)) {
                walk.enter(inference.children(part));
            } else if !self.has_candidate(inference, clone, part) {
                return true;
            }
        }
        false
    }

    /// A type that a bound makes `Copy` is cloned by copying, if its contents can't be cloned.
    pub(super) fn clones_by_assumed_copy(
        &self,
        inference: &Inference,
        asked: &Asked,
        head: Head,
    ) -> bool
        requires ready { IsReady self.now inference.now }
        requires asked { HasAsked inference.now.table asked.now }
    {
        if matches!(head, Head::Parameter(_))
            || self.items.lang(LangItem::Clone) != Some(asked.trait_id)
        {
            return false;
        }
        self.has_own_bound(inference, asked, LangItem::Copy)
            && self.has_uncloned_parameter(inference, asked.trait_id, asked.self_ty)
    }

    /// If the item assumes that a type is `FnPtr`, its impls are among those of function pointers.
    #[inline]
    fn filed_under(&self, inference: &Inference, asked: &Asked, head: Head) -> Head
        requires ready { IsReady self.now inference.now }
        requires asked { HasAsked inference.now.table asked.now }
    {
        match head {
            Head::Parameter(_) | Head::Part(_)
                if self.has_own_bound(inference, asked, LangItem::FnPtr) => ANY_FUNCTION,
            other => other,
        }
    }

    /// Whether the item assumes this marker of the type that is asked about.
    fn has_own_bound(&self, inference: &Inference, asked: &Asked, marker: LangItem) -> bool
        requires ready { IsReady self.now inference.now }
        requires asked { HasAsked inference.now.table asked.now }
    {
        let wanted = self.items.lang(marker);
        for it in self.assumed() {
            if wanted == Some(it.trait_id())
                && matches!(inference.children(it.bound()).first(), Some(&subject) if crate::bounds::are_equal(inference, subject, asked.self_ty))
            {
                return true;
            }
        }
        false
    }

    /// Whether some impl's header could fit the bound.
    pub(crate) fn may_fit_impl(&self, inference: &Inference, trait_id: ItemId, bound: Ty) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table bound }
    {
        self.fitting_impls(inference, trait_id, bound) > 0
    }

    /// How many impls' headers could fit the bound.
    pub fn fitting_impls(&self, inference: &Inference, trait_id: ItemId, bound: Ty) -> u32
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table bound }
    {
        let subject = inference.child(bound, 0);
        let mut count = self.may_fit_unsized(inference, trait_id, subject, Some(bound)) as u32;
        let asked = Asked {
            trait_id,
            self_ty: subject,
            whole: Some(bound),
            at_once: None,
        };
        let mut room = Vec::new();
        let for_head = self.impls.for_bound(
            inference,
            &asked,
            inference.head(asked.self_ty),
            &mut room,
        );
        for &id in for_head.iter().chain(self.impls.blanket(trait_id)) {
            let Some((item, header)) = candidate(self.items, id, trait_id) else {
                continue;
            };
            let (self_fit, others_fit) = match_header(
                inference,
                item.table(),
                header,
                subject,
                Some(bound),
                &mut SmallVec::new(),
            );
            if self_fit.max(others_fit) != Fit::No {
                count = count.saturating_add(1);
            }
        }
        count
    }

    /// Whether an impl that the index lacks, or that core may gain, could fit too. Then a sole one
    /// mustn't decide a number.
    fn may_have_other_impls(&self, inference: &Inference, asked: &Asked) -> bool
        requires ready { IsReady self.now inference.now }
        requires asked { HasAsked inference.now.table asked.now }
        requires is_trait { IsTrait self.now.items.now asked.now.trait_id }
    {
        match self.items.known(asked.trait_id).lang() {
            Some(LangItem::Into | LangItem::TryFrom) => true,
            // Its fallback boxes any error.
            Some(LangItem::From) if self.is_boxed_dyn(inference.head(asked.self_ty)) => true,
            Some(LangItem::IntoIterator) => match self.items.known_lang(LangItem::Iterator) {
                Some(iterator) => self.has_candidate(inference, iterator, asked.self_ty),
                None => false,
            },
            Some(lang) => crate::operators::may_be_left_out(inference, lang, asked),
            None => false,
        }
    }

    fn is_boxed_dyn(&self, head: Head) -> bool {
        matches!(head, Head::Named(id) if self.items.lang(LangItem::BoxDyn) == Some(id))
    }

    /// `head` is that of the bound's `Self`. With `sole`, the other impls have been ruled out.
    #[inline]
    pub(crate) fn find_default(
        &self,
        inference: &mut Inference,
        asked: &Asked,
        head: Head,
        sole: Option<ItemId>,
        next: &mut Vec<Goal>,
    ) -> Finding<'a>
        requires ready { IsReady self.now inference.old }
        requires asked { HasAsked inference.old.table asked.now }
        requires is_trait { IsTrait self.now.items.now asked.now.trait_id }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { IsFinding self.now inference.new next.old next.new result }
    {
        let trait_id = asked.trait_id;
        if self.waits_for_unsized(inference, asked) {
            return Outcome::Ready(Found::Unsure);
        }

        let rule = self.impls.rule(trait_id);
        if rule == Some(Rule::Spelled) {
            return Outcome::Ready(self.spell(inference, asked, next));
        }
        if rule == Some(Rule::NotGeneric)
            && let Some(found) = self.refuse_generic(inference, asked.self_ty)
        {
            return Outcome::Ready(found);
        }
        if rule == Some(Rule::IsEnum)
            && let Some(found) = self.refuse_unless_enum(head)
        {
            return Outcome::Ready(found);
        }
        if rule == Some(Rule::Call)
            && let Some(listed) = self.ranked_call(inference, trait_id, asked.self_ty)
            && !self.has_own_impl(inference, asked, head)
        {
            return Outcome::Ready(match self.call_through(inference, asked, listed) {
                Some(witness) => Found::Witness(witness),
                None => Found::Nothing,
            });
        }
        if may_have_impl(rule, head) && !self.clones_by_assumed_copy(inference, asked, head) {
            let filed = self.filed_under(inference, asked, head);
            match self.find_impl(inference, asked, filed, sole, next) {
                Outcome::Ready(Found::Nothing) => {}
                by_impl => return by_impl,
            }
        }

        if !matches!(
            self.pretense,
            Pretense::Nothing | Pretense::UnsizedArguments | Pretense::ImplicitDrops
        ) && self.may_fit_missing_impl(inference, asked)
        {
            return Outcome::Ready(Found::Unsure);
        }

        self.find_by_rule(inference, rule, asked, next)
    }

    #[inline]
    fn find_by_rule(
        &self,
        inference: &mut Inference,
        rule: Option<Rule>,
        asked: &Asked,
        next: &mut Vec<Goal>,
    ) -> Finding<'a>
        requires ready { IsReady self.now inference.old }
        requires asked { HasAsked inference.old.table asked.now }
        requires is_trait { IsTrait self.now.items.now asked.now.trait_id }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { IsFinding self.now inference.new next.old next.new result }
    {
        if let Some(rule) = rule
            && let Some(finding) = self.find_built_in(inference, rule, asked, next)
        {
            return finding;
        }
        let Some(fallback) = self.impls.fallback(asked.trait_id) else {
            return Outcome::Ready(Found::Nothing);
        };
        match fallback.item(self.items) {
            Some(item) => Outcome::Ready(self.infer_from_impl(inference, item, asked, next)),
            None => Outcome::Ready(Found::Nothing),
        }
    }

    fn find_impl(
        &self,
        inference: &mut Inference,
        asked: &Asked,
        head: Head,
        sole: Option<ItemId>,
        next: &mut Vec<Goal>,
    ) -> Finding<'a>
        requires ready { IsReady self.now inference.old }
        requires asked { HasAsked inference.old.table asked.now }
        requires is_trait { IsTrait self.now.items.now asked.now.trait_id }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { IsFinding self.now inference.new next.old next.new result }
    {
        let trait_id = asked.trait_id;
        let mut possible: u32 = 0;
        let mut inferable = None;

        let mut room = Vec::new();
        let for_head = self.impls.for_bound(inference, asked, head, &mut room);
        let mut is_cut_short = false;
        for round in 0..3 {
            let ids = match round {
                0 => for_head,
                1 if is_cut_short => self.impls.open_in_argument(trait_id, head),
                1 => continue,
                _ => self.impls.blanket(trait_id),
            };
            for &id in ids {
                if matches!(sole, Some(only) if only != id) {
                    continue;
                }
                let Some((item, header)) = candidate(self.items, id, trait_id) else {
                    continue;
                };

                let mut matched = SmallVec::new();
                let (self_fit, others_fit) = match_header(
                    inference,
                    item.table(),
                    header,
                    asked.self_ty,
                    asked.whole,
                    &mut matched,
                );
                match self_fit.max(others_fit) {
                    fit @ (Fit::Yes | Fit::IfProjections) => {
                        if sole.is_none()
                            && self.has_rival(inference, asked, head, item)
                            && let Some(finding) = self.find_among_rivals(
                                inference, asked, head, id, next,
                            )
                        {
                            return finding;
                        }
                        if fit == Fit::Yes {
                            return self.use_impl(asked.at_once, inference, item, matched, next);
                        }
                        return Outcome::Ready(self.infer_from_impl(inference, item, asked, next));
                    }
                    Fit::No => continue,
                    // What an `impl Trait` promises comes before any blanket impl.
                    _ if matches!(self.items.known_impl(id).origin(), types::Origin::Opaque(_)) => {
                        return Outcome::Ready(self.infer_from_impl(inference, item, asked, next));
                    }
                    Fit::IfNumbers if self.may_have_other_impls(inference, asked) => {}
                    Fit::IfNumbers => inferable = Some(item),
                    // This could put a witness into a type after the screening has counted those.
                    Fit::Maybe if self.screenings > 0 => {}
                    Fit::Maybe
                        if self_fit == Fit::Yes && self.impls.rule(trait_id) == Some(Rule::Call) =>
                        { inferable = Some(item) }
                    // Lookup has left the type's witnesses open, but the impl's bounds still count.
                    Fit::Maybe if others_fit == Fit::Yes && self.pretense == Pretense::AnyWitness =>
                        { inferable = Some(item) }
                    Fit::Maybe => {}
                }
                possible = possible.saturating_add(1);
                // With two possible, only an impl that surely fits matters.
                if possible == 2 && round == 0 && self.only_open_may_fit(inference, asked, head) {
                    is_cut_short = true;
                    break;
                }
            }
        }

        Outcome::Ready(match (possible, inferable) {
            (0, _) => Found::Nothing,
            (1, Some(item)) => self.infer_from_impl(inference, item, asked, next),
            _ => Found::Unsure,
        })
    }

    /// Whether an unknown keeps each impl for this head from surely fitting, apart from those of
    /// `open_in_argument`. What an `impl Trait` promises is chosen all the same.
    fn only_open_may_fit(&self, inference: &Inference, asked: &Asked, head: Head) -> bool
        requires ready { IsReady self.now inference.now }
        requires asked { HasAsked inference.now.table asked.now }
    {
        if matches!(head, Head::Unknown(_)) {
            return true;
        }
        let Some(bound) = asked.whole else {
            return false;
        };
        matches!(inference.children(bound).get(1), Some(&argument)
            if inference.unknown_kind(argument) == Some(UnknownKind::Any))
            && !self.is_opaque(head)
            // The parts of `Self` may have put the impls in another order.
            && (inference.children(asked.self_ty).is_empty()
                || self.impls.open_in_argument(asked.trait_id, head).len() <= 1)
    }

    fn is_opaque(&self, head: Head) -> bool {
        if let Head::Named(id) = head
            && let Some(item) = self.items.find(id)
            && let ItemKind::Type(it) = item.kind()
        {
            return matches!(it.origin(), types::Origin::Opaque(_));
        }
        false
    }

    pub(crate) fn use_impl(
        &self,
        at_once: Option<Budget>,
        inference: &mut Inference,
        item: &'a Item,
        matched: Matched,
        next: &mut Vec<Goal>,
    ) -> Finding<'a>
        requires item { IsImplIn self.now.items.now item.now }
        requires matched { HasIndexed inference.old.table matched }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { IsFinding self.now inference.new next.old next.new result }
        ensures built { IsBuilt result }
    {
        if item.generics().parameters().is_empty() {
            inference.require_outliving_types(item, &[], next);
            return Outcome::Ready(Found::Witness(impl_witness(inference, item, &[])));
        }

        let mut using = Using {
            at_once,
            parameters: Parameters::new(item, matched),
            arguments: SmallVec::new(),
        };
        let advanced = self.keep_using(inference, &mut using, next);
        if let Outcome::Ready(witness) = advanced {
            return Outcome::Ready(Found::Witness(witness));
        }
        Building::Impl(using).into_finding(advanced)
    }

    /// `found` is the next parameter's witness. Without one, it gets an unknown and a goal.
    pub(super) fn use_found(
        &self,
        inference: &mut Inference,
        using: &mut Using<'a>,
        found: Option<Ty>,
        next: &mut Vec<Goal>,
    ) -> Advanced
        requires using { CanUse self.now.items.now inference.old.table using.old }
        requires left { HasNext using.old.parameters }
        requires found { HasAny inference.old.table found }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has {
            IsAdvanced self.now inference.new next.new (Building.Impl using.new) result
        }
    {
        using
            .parameters
            .supply(inference, found, &mut using.arguments);
        self.keep_using(inference, using, next)
    }

    fn keep_using(
        &self,
        inference: &mut Inference,
        using: &mut Using<'a>,
        next: &mut Vec<Goal>,
    ) -> Advanced
        requires { CanUse self.now.items.now inference.old.table using.old }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has {
            IsAdvanced self.now inference.new next.new (Building.Impl using.new) result
        }
    {
        while let Some((trait_id, ty)) = using.parameters.advance(inference, &mut using.arguments) {
            if let Some(trial) = Trial::begin(using.at_once, inference, trait_id, ty, next) {
                return Outcome::Needs(trial);
            }
            using
                .parameters
                .supply(inference, None, &mut using.arguments);
        }

        let (item, arguments) = (using.parameters.item, using.arguments.as_slice());
        inference.require_bounds_from(item, using.parameters.first_unsolved, arguments, next);
        Outcome::Ready(impl_witness(inference, item, arguments))
    }

    /// Gives the first parameter whose bound still needs a goal.
    pub(super) fn add_arguments(
        &self,
        at_once: Option<Budget>,
        inference: &mut Inference,
        item: &Item,
        matched: Matched,
        arguments: &mut SmallVec<Ty>,
        next: &mut Vec<Goal>,
    ) -> usize
        requires ready { IsReady self.now inference.old }
        requires item { IsIn self.now.items.now item.now }
        requires matched { HasIndexed inference.old.table matched }
        requires arguments { HasAll inference.old.table arguments.old }
        ensures length {
            length arguments.new ≡ length arguments.old + length item.now.generics.parameters
        }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures arguments { HasAll inference.new.table arguments.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
    {
        let mut parameters = Parameters::new(item, matched);
        while let Some((trait_id, ty)) = parameters.advance(inference, arguments) {
            let found = self.find_at_once(at_once, inference, trait_id, ty, next);
            parameters.supply(inference, found, arguments);
        }
        parameters.first_unsolved
    }

    /// Sets the bound's unknowns so that the impl fits.
    pub(crate) fn infer_from_impl(
        &self,
        inference: &mut Inference,
        item: &Item,
        asked: &Asked,
        next: &mut Vec<Goal>,
    ) -> Found
        requires ready { IsReady self.now inference.old }
        requires item { IsIn self.now.items.now item.now }
        requires asked { HasAsked inference.old.table asked.now }
        requires is_trait { IsTrait self.now.items.now asked.now.trait_id }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { HasFound inference.new.table result }
    {
        let Some(header) = header_for(item, asked.trait_id) else {
            return Found::Nothing;
        };
        let bound = asked.bound(self.items(), inference);
        let actual = SmallVec::from_slice(arguments_of(inference, bound));
        let arguments = inference.fresh_arguments(item);

        for index in 0..actual.len() {
            let Some(&written) = item.table().children_at(header).get(index) else {
                inference.note_flaw();
                return Found::Nothing;
            };
            let expected = inference.instantiate(item.table(), written, arguments.as_slice(), next);
            if !inference.unify(expected, actual.as_slice()[index]) {
                return Found::Nothing;
            }
        }

        inference.require_bounds(item, arguments.as_slice(), next);
        Found::Witness(impl_witness(inference, item, arguments.as_slice()))
    }
}
