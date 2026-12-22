// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Named impls. The solver never searches for one, so it uses only those that are written or imported.

ghost { from Rattle.traits.specs.Assumptions use HasAsked, HasFound };
ghost { from Rattle.traits.specs.Pending use IsFinding };
ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.traits.types use matching-Fit as Fit };
ghost { from Rattle.types.specs.Closure.Closed use HasItsTypes, IsClosed };
ghost { from Rattle.types.specs.Known use IsImpl, IsIn, IsTrait, Keeps };
ghost { from Rattle.types.specs.Closure.Mentions use sort_of };
ghost { from Rattle.types.specs.Ranges use AddsGoals, HasBoth, HasIndexed };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from Rattle.types.types use closed-Sort as Sort };
ghost { from RattleLemmas.Options use IfSome };

use crate::assumed::bounds_on;
use crate::bounds::{argument_count, impl_witness, trait_in};
use crate::impls::implemented;
use crate::matching::{Fit, Matched, match_header};
use crate::proved::Solver;
use crate::solver::pending::{Finding, Outcome};
use crate::solver::{Asked, Found};
use base::{ItemId, SmallVec};
use types::proved::Inference;
use types::{Goal, Head, Item, ItemKind, Items, Owner, Parameter, Sort, Ty, UnknownKind};
use walk::{Preorder, Seen};

impl<'a> Solver<'a> {
    /// Whether an imported impl may override this type's default.
    pub fn is_overridden(&self, inference: &Inference, trait_id: ItemId, self_ty: Ty) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table self_ty }
    {
        let asked = Asked {
            trait_id,
            self_ty,
            whole: None,
            at_once: None,
        };
        for &id in self.imported() {
            if self.import_fit(inference, id, &asked, &mut SmallVec::new()) != Fit::No {
                return true;
            }
        }
        false
    }

    /// How many imported impls fit a bound. With more than one, it is stuck for good.
    pub fn imports_fitting(&self, inference: &Inference, bound: Ty) -> u32
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table bound }
    {
        let Some(asked) = taken_apart(inference, bound) else {
            return 0;
        };

        let mut fitting: u32 = 0;
        for &id in self.imported() {
            if self.import_fit(inference, id, &asked, &mut SmallVec::new()) <= Fit::IfProjections {
                fitting = fitting.saturating_add(1);
            }
        }
        fitting
    }

    #[inline(never)]
    pub(crate) fn find_imported(
        &self,
        inference: &mut Inference,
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
        let mut sole = None;
        for &id in self.imported() {
            if self.import_fit(inference, id, asked, &mut SmallVec::new()) != Fit::No {
                if sole.is_some() {
                    return Outcome::Ready(Found::Unsure);
                }
                sole = self.items().find_known(id);
            }
        }
        let Some(item) = sole else {
            return Outcome::Ready(Found::Nothing);
        };

        inference.note_named_impl();
        let mut matched = SmallVec::new();
        let found = match self.import_fit(inference, item.id(), asked, &mut matched) {
            Fit::Yes => return self.use_impl(asked.at_once, inference, item, matched, next),
            Fit::IfNumbers if self.has_default_for(inference, asked) => Found::Unsure,
            Fit::IfProjections | Fit::IfNumbers => self.infer_from_impl(
                inference, item, asked, next,
            ),
            Fit::Maybe | Fit::No => Found::Unsure,
        };
        Outcome::Ready(found)
    }

    /// If so, an import mustn't decide the types of the bound's numbers.
    fn has_default_for(&self, inference: &mut Inference, asked: &Asked) -> bool
        requires ready { IsReady self.now inference.old }
        requires asked { HasAsked inference.old.table asked.now }
        requires is_trait { IsTrait self.now.items.now asked.now.trait_id }
        ensures { Continues self.now inference.old inference.new }
    {
        let bound = asked.bound(self.items(), inference);
        self.may_fit_impl(inference, asked.trait_id, bound)
            || self.impls().fallback(asked.trait_id).is_some()
    }

    /// In a default impl of a trait, the head of its type.
    fn own_default_head(&self) -> Option<Head> {
        let owner = match self.item().kind() {
            ItemKind::Function(signature) => Some(signature.owner()),
            _ => self.item().constant().map(|it| it.0),
        };
        let item = match owner {
            Some(Owner::Impl(id)) => self.items().find_known(id)?,
            _ => self.item(),
        };
        if item.is_named_impl() {
            None
        } else {
            item.self_head()
        }
    }

    fn import_fit(
        &self,
        inference: &Inference,
        id: ItemId,
        asked: &Asked,
        matched: &mut Matched,
    ) -> Fit
        requires ready { IsReady self.now inference.now }
        requires asked { HasAsked inference.now.table asked.now }
        requires matched { HasIndexed inference.now.table matched.old }
        ensures matched { HasIndexed inference.now.table matched.new }
        ensures is_impl { (result ≡ Fit.No) ⊎ IsImpl self.now.items.now id }
    {
        match self.items().find_known(id) {
            Some(item) if item.overrides_default(self.own_default_head()) => impl_fit(
                inference, item, asked, matched,
            ),
            _ => Fit::No,
        }
    }

    /// Checks a witness that was written, or that a type holds. A search might find another.
    #[inline(never)]
    pub(crate) fn confirm(
        &self,
        inference: &mut Inference,
        witness: Ty,
        bound: Ty,
        next: &mut Vec<Goal>,
    ) -> Option<Found>
        requires ready { IsReady self.now inference.old }
        requires has { HasBoth inference.old.table witness bound }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { IfSome result (HasFound inference.new.table) }
    {
        let wanted = trait_in(inference.head(bound))?;
        let (Head::Impl(id), children) = inference.node(witness) else {
            let assumed = self.assumed_by(inference, witness, next)?;
            return if assumed.trait_id() == wanted {
                Some(assumed.apply(inference, bound))
            } else {
                None
            };
        };

        let arguments = SmallVec::from_slice(children);
        let item = self.items().find_known(id)?;
        let (trait_id, header) = implemented(item)?;
        if trait_id != wanted {
            return None;
        }
        if item.is_named_impl() {
            inference.note_named_impl();
        }

        for index in 0..argument_count(inference, bound) {
            let written = *item.table().children_at(header).get(index)?;
            let expected = inference.instantiate(item.table(), written, arguments.as_slice(), next);
            let actual = *inference.children(bound).get(index)?;
            if !inference.unify(expected, actual) {
                return None;
            }
        }
        if !self.recalls_bounds(inference, witness) {
            inference.require_bounds(item, arguments.as_slice(), next);
        }
        Some(Found::Witness(witness))
    }
}

/// A named impl takes a supertrait from its own name, if it can. `bound` is its trait's part `index`,
/// and the result has an unknown for each witness that the namesake needs.
pub(crate) fn supertrait_by_name(
    items: &Items,
    inference: &mut Inference,
    item: &Item,
    index: u32,
    bound: Ty,
) -> Option<Ty>
    requires item { IsIn items.now item.now }
    requires has { Has inference.old.table bound }
    ensures keeps { Keeps items.now inference.old inference.new }
    ensures has { HasAny inference.new.table result }
{
    let (trait_id, _) = implemented(item)?;
    let asked = taken_apart(inference, bound)?;
    if !bounds_on(items, trait_id, 0)
        .as_slice()
        .contains(&(index, asked.trait_id))
    {
        return None;
    }

    let namesake = best_namesake(items, inference, item, &asked)?;
    let (mut arguments, mut position) = (SmallVec::new(), 0u32);
    for parameter in namesake.generics().parameters() {
        arguments.push(match parameter {
            Parameter::Witness(_) => inference.fresh(UnknownKind::Any),
            _ => inference.leaf(Head::Parameter(position)),
        });
        position = position.saturating_add(1);
    }
    Some(impl_witness(inference, namesake, arguments.as_slice()))
}

fn best_namesake<'a>(
    items: &'a Items,
    inference: &Inference,
    item: &Item,
    asked: &Asked,
) -> Option<&'a Item>
    requires asked { HasAsked inference.now.table asked.now }
    requires closed { IsClosed items.now }
    ensures { IfSome result (λ it. IsImpl items.now it.now.path.id × IsIn items.now it.now) }
{
    let (mut best, mut best_fit) = (None, Fit::No);
    for &id in item.namesakes() {
        let fit = impl_fit(
            inference,
            items.find_known(id)?,
            asked,
            &mut SmallVec::new(),
        );
        if !matches!(fit, Fit::No) && fit < best_fit {
            best = Some(id);
            best_fit = fit;
        }
    }
    items.find_known(best?)
}

/// The first named impl anywhere in a type or a witness.
pub fn named_impl_in(items: &Items, inference: &Inference, ty: Ty) -> Option<Ty>
    requires { Has inference.now.table ty }
    ensures { HasAny inference.now.table result }
{
    let (mut walk, mut seen) = (Preorder::new(ty), Seen::new());
    while let Some(part) = walk.next() {
        if let Head::Impl(id) = inference.head(part) {
            match items.find_known(id) {
                Some(item) if item.is_named_impl() => return Some(part),
                Some(_) => {}
                None => continue,
            }
        }
        if seen.is_new(inference.resolve(part)) {
            walk.enter(inference.children(part));
        }
    }
    None
}

/// Whether an impl with this one's name implements the trait.
pub fn name_implements(items: &Items, item: &Item, trait_id: ItemId) -> bool
    requires { IsClosed items.now }
{
    for &id in item.namesakes() {
        if trait_of_impl(items, id) == Some(trait_id) {
            return true;
        }
    }
    false
}

pub fn trait_of_impl(items: &Items, id: ItemId) -> Option<ItemId>
    requires { IsClosed items.now }
{
    Some(implemented(items.find_known(id)?)?.0)
}

fn taken_apart(inference: &Inference, bound: Ty) -> Option<Asked>
    requires { Has inference.now.table bound }
    ensures { IfSome result (HasAsked inference.now.table) }
{
    Some(Asked {
        trait_id: trait_in(inference.head(bound))?,
        self_ty: *inference.children(bound).first()?,
        whole: Some(bound),
        at_once: None,
    })
}

pub(crate) fn impl_fit(
    inference: &Inference,
    item: &Item,
    asked: &Asked,
    matched: &mut Matched,
) -> Fit
    requires item { HasItsTypes item.now }
    requires asked { HasAsked inference.now.table asked.now }
    requires matched { HasIndexed inference.now.table matched.old }
    ensures matched { HasIndexed inference.now.table matched.new }
    ensures is_impl { (result ≡ Fit.No) ⊎ (sort_of item.now.kind ≡ Sort.Impl) }
{
    match implemented(item) {
        Some((trait_id, header)) if trait_id == asked.trait_id => {
            let (self_fit, others_fit) = match_header(
                inference,
                item.table(),
                header,
                asked.self_ty,
                asked.whole,
                matched,
            );
            self_fit.max(others_fit)
        }
        _ => Fit::No,
    }
}
