// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Fills a trait's slots for a `dyn`, each as its [`Role`] says.

ghost { from Rattle.statements.specs.Subjects use BacksSlot };

use crate::names::{Library, logic};
use crate::scope::implicit::at_levels;
use crate::scope::{Arguments, Slot, Sort, Value};
use crate::terms::Selection;
use crate::traits::object_traits::{Role, role_of};
use crate::writing::{
    Draft, Instance, Wanted, argument, argument_under_regions, draft, value_type,
};
use crate::{Error, Feature};
use antt::Term;
use base::checked;
use std::sync::Arc;
use types::TraitRef;

/// Where the slots that a `dyn` gives come from.
#[derive(Drop)]
enum Site<'a> {
    /// The selected ones are the outermost variables, after any for the declarations.
    Definition(Selection),
    /// With its associated types, and those of its supertraits.
    Bound(Vec<(u32, Value<'a>)>, Vec<(u32, Value<'a>)>),
}

#[derive(Drop)]
pub(super) struct Filling<'a> {
    of: TraitRef<'a>,
    /// Its selection is what is filled.
    instance: Arc<Instance<'a>>,
    site: Site<'a>,
}

impl<'a> Filling<'a> {
    /// Fills the plain slots, in a definition that binds the given ones among `bound`.
    pub(super) fn in_definition(of: TraitRef<'a>, bound: Selection) -> Result<Self, Error> {
        Ok(Filling {
            of,
            instance: Instance::new(of.item(), &Arguments::none(), Selection::Plain)?,
            site: Site::Definition(bound),
        })
    }

    /// Sources are written under a λ for the lifetimes that the bound binds.
    pub(super) fn at_bound(bound: &super::Bound<'a>, filled: Selection) -> Result<Self, Error> {
        Ok(Filling {
            of: bound.of,
            instance: Instance::new(bound.of.item(), &bound.arguments, filled)?,
            site: Site::Bound(bound.fixed.clone(), bound.inherited.clone()),
        })
    }

    /// Applies one of the trait's definitions for a `dyn` to the slots that it gives.
    pub(super) fn apply_to_given(&self, function: Term) -> Draft<'a> {
        let mut applied = draft(function);
        for slot in self.instance.scope.slots() {
            if is_given(self.of, slot, self.instance.selection) {
                applied = applied.apply(self.given(slot));
            }
        }
        applied
    }

    /// The same, with each type quoted.
    pub(super) fn apply_to_quoted(&self, function: Term) -> Draft<'a> {
        let mut applied = draft(function);
        for slot in self.instance.scope.slots() {
            if is_given(self.of, slot, self.instance.selection) {
                applied = applied.apply(if slot.sort == Sort::Type {
                    draft(logic("quoted_source")).apply(self.given(slot))
                } else {
                    self.given(slot)
                });
            }
        }
        applied
    }

    /// The members of a bound that the `dyn` hides.
    pub(super) fn defaults(&self, slot: &Slot) -> Draft<'a> {
        let cited = Library::Contracts.cite(self.of.item().path(), &defaults_name(slot));
        self.apply_to_given(match &self.site {
            Site::Definition(_) => cited,
            Site::Bound(..) => at_levels(cited, &self.instance.at.levels),
        })
    }

    /// The plain ones among the first `count` slots, but never the trait's own members.
    pub(super) fn first(&self, count: usize) -> Vec<Draft<'a>> {
        let mut all = Vec::new();
        for slot in self.instance.scope.slots.first(count) {
            match role_of(self.of, slot) {
                Some(Role::Hidden | Role::Unread | Role::Future(..)) => {
                    all.push(draft(logic("DynValue")))
                }
                Some(Role::Defaults) => all.push(self.defaults(slot)),
                _ if is_given(self.of, slot, Selection::Plain) => all.push(self.given(slot)),
                _ => {}
            }
        }
        all
    }

    /// Applies a definition to the plain slots, up to the trait's own members.
    pub(super) fn apply_to_plain(&self, function: Term) -> Draft<'a> {
        draft(function).apply_all(self.first(self.instance.scope.slots().len()))
    }

    fn given(&self, slot: &Slot) -> Draft<'a>
        requires { BacksSlot self.now.instance.scope.slots slot.now }
    {
        let has_sources = self.instance.selection.has_sources();
        match (&self.site, role_of(self.of, slot)) {
            (Site::Definition(bound), _) => draft(self.variable(slot, *bound)),
            (Site::Bound(fixed, _), Some(Role::Fixed(index))) => fixed_type(
                fixed,
                index,
                has_sources,
            ),
            (Site::Bound(_, inherited), Some(Role::Inherited)) => fixed_type(
                inherited,
                checked::to_u32(slot.index),
                has_sources,
            ),
            _ if has_sources => argument_under_regions(&self.instance, slot),
            _ => argument(&self.instance, slot),
        }
    }

    fn variable(&self, slot: &Slot, bound: Selection) -> Term {
        let mut level: usize = if bound.has_sources() { 1 } else { 0 };
        for earlier in self.instance.scope.slots.first(slot.index) {
            if is_given(self.of, earlier, bound) {
                level = level.saturating_add(1);
            }
        }

        let is_type = matches!(slot.sort, Sort::Type | Sort::ByLifetimes);
        if is_type && bound.has_sources() && !self.instance.selection.has_sources() {
            return Term::project(Term::Local(level), "Value");
        }
        Term::Local(level)
    }
}

/// Whether it is selected, and a `dyn` gives it.
pub(super) fn is_given(of: TraitRef<'_>, slot: &Slot, selection: Selection) -> bool {
    selection.has(slot.sort)
        && matches!(
            role_of(of, slot),
            Some(Role::Argument | Role::Fixed(_) | Role::Inherited)
        )
}

/// Of the definition that fills a slot with default members.
pub(super) fn defaults_name(slot: &Slot) -> String {
    format!("dyn_members-{}", slot.name)
}

fn fixed_type<'a>(fixed: &[(u32, Value<'a>)], index: u32, has_sources: bool) -> Draft<'a> {
    for (part, ty) in fixed {
        // No listed method has an open one in its signature, so only its values matter.
        if *part == index && super::is_left_open(ty) {
            return draft(if has_sources {
                super::hiding::open_source(0, index, false)
            } else {
                logic("DynValue")
            });
        } else if *part == index {
            return if has_sources {
                Draft::Wanted(Wanted::SourceUnderRegions(ty.clone()))
            } else {
                value_type(ty)
            };
        }
    }
    Draft::Written(Err(Error::Unsupported(Feature::Dyn)))
}
