// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! In the dialect, a generic impl has implicit bounds, and so must a type or a derive that uses one.
//!
//! The others go without, since more bounds would only limit their users. Which ones need them shows once
//! their fields have resolved, and other headers have used them by then. So the crate resolves again.

ghost { from Rattle.resolve.specs.Presence use KeepsItems };
ghost { from Rattle.types.specs.Table use Has };

use super::stages::own_type_and_trait;
use super::{Place, Resolver};
use crate::Definitions;
use crate::steps::is_derivable;
use base::ItemId;
use parallel::{cheap_cuts, concat};
use pool::Pool;
use std::collections::HashSet;
use traits::{Impls, check_derived};
use types::{Head, Inference, ItemKind, LangItem, Origin, Table, Ty};

/// The types that are known to need more bounds.
#[derive(Clone, Drop)]
pub struct Bounded {
    /// Each of these holds a witness of all its bounds, written or implicit.
    pub(crate) types: HashSet<ItemId>,
    /// The derives on each of these have the implicit bounds.
    pub(crate) derives: HashSet<ItemId>,
}

impl Bounded {
    pub fn new() -> Self {
        Bounded {
            types: HashSet::new(),
            derives: HashSet::new(),
        }
    }

    pub fn count(&self) -> usize {
        self.types.len().saturating_add(self.derives.len())
    }
}

impl<'s> Resolver<'s> {
    /// A field of each of the `short` types lacks a witness.
    pub(super) fn bound_types(&mut self, short: &[ItemId])
        ensures { KeepsItems self.old self.new }
    {
        let earlier = &self.definitions.bounded.types;
        self.definitions.bounded.types = self.with_holders(earlier, short);
    }

    pub(super) fn bound_derives(&mut self, pool: &Pool)
        ensures { KeepsItems self.old self.new }
    {
        let Some(impls) = &self.impls else {
            return;
        };
        let (definitions, all) = (&self.definitions, self.locations.as_slice());
        let short = concat(pool.map(
            &cheap_cuts(pool, all.len()),
            |cut|
                requires { cut.now.end ≤ length all.now }
            { with_failing_derive(definitions, impls, cut.within(all)) },
        ));

        let earlier = &self.definitions.bounded.derives;
        self.definitions.bounded.derives = self.with_holders(earlier, &short);
    }

    /// Both sets, and the types that pass a parameter to one of them. Those would fail in the next try.
    fn with_holders(&self, earlier: &HashSet<ItemId>, short: &[ItemId]) -> HashSet<ItemId> {
        let (mut all, mut latest) = (earlier.clone(), short.to_vec());
        while !latest.is_empty() {
            for &id in &latest {
                all.insert(id);
            }
            latest = self.new_holders(&all);
        }
        all
    }

    fn new_holders(&self, held: &HashSet<ItemId>) -> Vec<ItemId> {
        let mut holders = Vec::new();
        for place in &self.locations {
            if !held.contains(&place.id) && is_holder(&self.definitions, place.id, held) {
                holders.push(place.id);
            }
        }
        holders
    }
}

fn is_holder(definitions: &Definitions, id: ItemId, held: &HashSet<ItemId>) -> bool {
    match definitions.items().find(id) {
        Some(item) => {
            matches!(item.kind(), ItemKind::Type(_))
                && passes_parameter_to(item.table(), held)
                && definitions.has_implicit_drop(id)
        }
        None => false,
    }
}

fn passes_parameter_to(table: &Table, ids: &HashSet<ItemId>) -> bool {
    for index in 0..table.len() {
        let ty = Ty::from_index(index);
        if matches!(table.head_at(ty), Head::Named(id) if ids.contains(&id))
            && has_parameter(table, ty)
        {
            return true;
        }
    }
    false
}

fn has_parameter(table: &Table, ty: Ty) -> bool
    requires { Has table.now ty }
{
    table.any_part(ty, |part| matches!(table.head_at(part), Head::Parameter(_)))
}

/// The types with a derive here whose trait a field lacks, or whose supertrait isn't met.
fn with_failing_derive(
    definitions: &Definitions,
    impls: &Impls,
    places: &[Place<'_>],
) -> Vec<ItemId> {
    let (mut short, mut inference) = (Vec::new(), Inference::new());
    for place in places {
        if let Some(id) = deriving_type(definitions, place)
            && check_derived(definitions.items(), impls, &mut inference, place.id).is_err()
        {
            short.push(id);
        }
    }
    short
}

/// If this is a derived impl that the implicit bounds could matter to, its type.
fn deriving_type(definitions: &Definitions, place: &Place<'_>) -> Option<ItemId> {
    let item = definitions.items().find(place.id)?;
    if !matches!(item.kind(), ItemKind::Impl(it) if it.origin() == Origin::Derived)
        || item.generics().parameters().is_empty()
        || !definitions.has_implicit_drop(place.id)
    {
        return None;
    }

    let (id, _, lang) = own_type_and_trait(definitions, item)?;
    let may_matter = match lang {
        Some(LangItem::Drop) => false,
        // An enum's default variant has no fields.
        Some(LangItem::Default) => !matches!(place.item.kind(), syntax::ItemKind::Enum(_)),
        _ => is_derivable(lang),
    };
    may_matter.then_some(id)
}
