// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The markers of futures and returned `impl Trait`s, which come from bodies and so aren't in the definitions.

ghost { from Rattle.resolve.specs.Scopes use Declares, IsReady };
ghost { from Rattle.types.specs.Ranges use HasAll };

use crate::Definitions;
use crate::scope::Scope;
use crate::steps::derive::unwritten_impl;
use crate::terms::{Arguments, TraitBound, trait_of};
use base::ItemId;
use std::collections::HashMap;
use types::proved::Inference;
use types::{Head, Item, ItemKind, Origin, Sort, Table, Ty};

/// How a hidden type has a marker.
#[derive(Clone, Drop)]
pub enum HiddenMarker {
    /// With the marker that each parameter needs, by its index.
    Rule(ItemId, Vec<(u32, ItemId)>),
    Impl(Box<Item>),
}

/// By the hidden type.
pub type HiddenMarkers = HashMap<ItemId, Vec<HiddenMarker>>;

impl HiddenMarker {
    /// The table has the bounds, which are on the type's parameters and their associated types.
    pub fn by_impl(
        definitions: &Definitions,
        id: ItemId,
        marker: ItemId,
        table: &Table,
        bounds: &[Ty],
    ) -> Option<Self> {
        if !definitions.items().is_closed() || !definitions.items().have_traits() {
            return None;
        }
        let hidden = definitions.items().find_known(id)?;
        let (types, mut scope) = (
            &mut Inference::new(),
            Scope::new(definitions, definitions.names().root()),
        );
        scope.inherit(types, hidden);
        let own = scope.own_arguments(types);
        assume_all(&mut scope, types, &own, table, bounds)?;

        let self_ty = own.make(types, Head::Named(hidden.id()));
        let bound = scope.plain_bound(types, self_ty, marker).ok()?;
        let mut items = unwritten_impl(&scope, types, hidden.path(), bound, Origin::Derived, false).ok()?;
        Some(HiddenMarker::Impl(Box::new(items.pop()?)))
    }

    pub fn is_same(&self, other: &HiddenMarker) -> bool {
        match (self, other) {
            (HiddenMarker::Rule(a, these), HiddenMarker::Rule(b, those)) => {
                *a == *b && *these == *those
            }
            (HiddenMarker::Impl(a), HiddenMarker::Impl(b)) => a.is_same(b),
            _ => false,
        }
    }

    /// Gives the type with its rules, and then its impls.
    pub(super) fn apply(all: &[HiddenMarker], hidden: &Item) -> Option<Vec<Item>> {
        let ItemKind::Type(plain) = hidden.kind() else {
            return None;
        };
        let (mut definition, mut impls) = (plain.clone(), Vec::new());
        for it in all {
            match it {
                HiddenMarker::Rule(marker, conditions) => {
                    definition.add_marker(*marker, conditions.clone())
                }
                HiddenMarker::Impl(item) => impls.push(Item::clone(item)),
            }
        }
        let (path, table, generics) = (
            hidden.path().clone(),
            hidden.table().clone(),
            hidden.generics().clone(),
        );
        let mut items = vec![Item::try_new(
            path,
            hidden.visibility(),
            None,
            table,
            generics,
            ItemKind::Type(definition)
        )?];
        items.append(&mut impls);
        Some(items)
    }
}

fn assume_all(
    scope: &mut Scope<'_>,
    types: &mut Inference,
    own: &Arguments,
    table: &Table,
    bounds: &[Ty],
) -> Option<()>
    requires ready { IsReady scope.old types.old }
    requires own { HasAll types.old.table own.now.terms }
    ensures { Declares scope.old scope.new types.old types.new }
{
    for &bound in bounds {
        if !table.has(bound) {
            return None;
        }
        let trait_id = trait_of(table.head_at(bound))?;
        if !scope.items().has(trait_id, Sort::Trait) {
            return None;
        }
        let ty = own.apply(types, table, bound);
        scope.assume(types, TraitBound { trait_id, ty });
    }
    Some(())
}
