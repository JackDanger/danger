// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a crate sees every impl that could ever meet a bound. Only then does a bound that fails
//! keep two impls apart.

ghost { from Rattle.traits.specs.Pending use CanAsk, IsFinding };
ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.types.specs.Ranges use AddsGoals };
ghost { from Rattle.types.specs.Table use Has };

use crate::bounds::{arguments_of, trait_in};
use crate::built_in::Rule;
use crate::check::orphans::share_a_crate;
use crate::proved::Solver;
use crate::solver::pending::{Finding, Outcome};
use crate::solver::{Asked, Found};
use base::ItemId;
use types::proved::Inference;
use types::{Goal, Head, Item, ItemKind, Items, LangItem, Ty};

impl<'a> Solver<'a> {
    /// It is unsure if the bound may hold elsewhere, though a search from here might find no witness.
    #[inline(never)]
    pub(crate) fn find_in_any_crate(
        &self,
        inference: &mut Inference,
        asked: &Asked,
        head: Head,
        next: &mut Vec<Goal>,
    ) -> Finding<'a>
        requires ready { IsReady self.now inference.old }
        requires asked { CanAsk self.now.items.now inference.old.table asked.now }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table next.old next.new }
        ensures has { IsFinding self.now inference.new next.old next.new result }
    {
        let bound = asked.bound(self.items(), inference);
        if !self.is_knowable(inference, asked, bound) {
            return Outcome::Ready(Found::Unsure);
        }

        // Generic code takes the fallback even for a type that has an impl.
        if let Some(fallback) = self.impls().fallback(asked.trait_id)
            && let Some(id) = fallback.id(self.items())
            && self.may_fit_impl(inference, asked.trait_id, bound)
        {
            return self.screen_fallback(inference, asked, id, next);
        }
        self.find_default(inference, asked, head, None, next)
    }

    pub(crate) fn is_knowable(&self, inference: &Inference, asked: &Asked, bound: Ty) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table bound }
        requires asked { CanAsk self.now.items.now inference.now.table asked.now }
    {
        let rule = self.impls().rule(asked.trait_id);
        if matches!(
            rule,
            Some(Rule::Drop | Rule::DynDrop | Rule::Send | Rule::Sync | Rule::Unpin)
        ) {
            return false;
        }

        let (mut has_own, mut has_open, mut has_boxed) = (false, false, false);
        for &argument in arguments_of(inference, bound) {
            if self.may_be_later_type(inference, argument) {
                return false;
            }
            if self.is_own_type(inference, argument, asked.trait_id) {
                has_own = true;
            } else {
                has_open |= inference.has_unknown(argument);
                has_boxed |= self.is_boxed(inference, argument);
            }
        }

        // An unknown could be a private type. An interface leaves out an impl that mentions one, if only
        // what is behind a pointer lets its crate write it. Making a type callable is a breaking change.
        share_a_crate(self.item(), self.items().known(asked.trait_id))
            || ((has_own || rule == Some(Rule::Call)) && !(has_open && has_boxed))
    }

    /// Whether it could be a type of a crate that depends on this one, or a pointer to such a type.
    fn may_be_later_type(&self, inference: &Inference, argument: Ty) -> bool
        requires { Has inference.now.table argument }
    {
        let mut ty = argument;
        while let Some(&pointee) = inference.children(ty).first() {
            if !self.is_transparent(inference.head(ty)) {
                break;
            }
            ty = pointee;
        }
        inference.unknown_kind(ty).is_some()
    }

    /// Whether it is a box, a `dyn` or the like, behind any references.
    fn is_boxed(&self, inference: &Inference, argument: Ty) -> bool
        requires { Has inference.now.table argument }
    {
        let mut ty = argument;
        while let (Head::Reference(_), &[pointee]) = inference.node(ty) {
            ty = pointee;
        }
        inference.head(ty) == Head::Dyn || self.is_transparent(inference.head(ty))
    }

    /// This includes all that the orphan rule looks through.
    fn is_transparent(&self, head: Head) -> bool {
        let Head::Named(id) = head else {
            return matches!(head, Head::Reference(_));
        };
        match self.items().find(id) {
            Some(item) => points_to_dyn(item)
                || matches!(item.kind(), ItemKind::Type(it) if it.dyn_form().is_some()),
            None => true,
        }
    }

    /// Whether the orphan rule counts it as this crate's. A pointer to a `dyn` may yet get the
    /// traits that the `dyn` lists.
    fn is_own_type(&self, inference: &Inference, argument: Ty, asked: ItemId) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table argument }
    {
        let mut ty = argument;
        while let Some(&pointee) = inference.children(ty).first() {
            if !looks_through(self.items(), self.item(), asked, inference.head(ty)) {
                break;
            }
            ty = pointee;
        }

        let Head::Named(id) = inference.head(ty) else {
            return inference.head(ty) == Head::Dyn && self.lists_own_trait(inference, ty);
        };
        let Some(item) = self.items().find(id) else {
            return false;
        };
        if share_a_crate(self.item(), item) {
            return true;
        }

        if counts_as_its_dyn(self.items(), item, asked)
            && let Some(&object) = inference.children(ty).first()
            && !self.dyn_lists(inference, object, asked, true)
        {
            return self.lists_own_trait(inference, object);
        }
        false
    }

    fn lists_own_trait(&self, inference: &Inference, object: Ty) -> bool
        requires { Has inference.now.table object }
    {
        for &bound in inference.children(object) {
            if let Some(trait_id) = trait_in(inference.head(bound))
                && let Some(listed) = self.items().find(trait_id)
                && share_a_crate(self.item(), listed)
            {
                return true;
            }
        }
        false
    }
}

/// Whether the orphan rule counts a pointer with this head as what it points to, in this item's crate.
pub(crate) fn looks_through(items: &Items, item: &Item, trait_id: ItemId, head: Head) -> bool {
    let Head::Named(id) = head else {
        return matches!(head, Head::Reference(_));
    };
    match (items.find(id), items.find(trait_id)) {
        (Some(pointer), Some(of_trait)) => {
            is_box(items, pointer) && !share_a_crate(item, pointer) && !describes_its_type(of_trait)
        }
        _ => false,
    }
}

fn is_box(items: &Items, item: &Item) -> bool {
    if let ItemKind::Type(definition) = item.kind()
        && let Some(id) = definition.dyn_form()
        && let Some(form) = items.find(id)
    {
        return form.lang() == Some(LangItem::BoxDyn) && share_a_crate(item, form);
    }
    false
}

/// Whether the orphan rule counts a pointer as the `dyn` that it points to.
pub(crate) fn counts_as_its_dyn(items: &Items, pointer: &Item, trait_id: ItemId) -> bool {
    points_to_dyn(pointer) && matches!(items.find(trait_id), Some(it) if !describes_its_type(it))
}

/// Only a pointer's own crate may say these things of it.
fn describes_its_type(of_trait: &Item) -> bool {
    matches!(of_trait.kind(), ItemKind::Trait(it) if it.is_marker())
        || matches!(
            of_trait.lang(),
            Some(LangItem::Copy | LangItem::Drop | LangItem::Model | LangItem::Owns)
        )
}

fn points_to_dyn(item: &Item) -> bool {
    matches!(
        item.lang(),
        Some(
            LangItem::RefDyn
                | LangItem::MutDyn
                | LangItem::PinDyn
                | LangItem::BoxDyn
                | LangItem::PinBoxDyn
        )
    )
}
