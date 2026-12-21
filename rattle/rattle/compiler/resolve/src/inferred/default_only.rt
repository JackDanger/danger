// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type that wraps a `BTreeSet<T>` needs the default `Ord` as much as the set does.
//! Likewise it keeps the invariants that the set does.

ghost { from Rattle.resolve.specs.Presence use Gains, HaveItems };
ghost { from Rattle.resolve.specs.Terms use HasItem };

use crate::Definitions;
use crate::headers::has_ghost_fields;
use crate::terms::trait_of;
use base::ItemId;
use types::{Head, Item, ItemKind, Items, Parameter, ProofView, Ty};

/// Gives each of these types the traits that its fields need the defaults of.
pub(crate) fn spread_default_only(
    definitions: &mut Definitions,
    types: &[&crate::collect::Declared<'_>],
)
    requires { HaveItems definitions.old.items types.now }
    ensures { Gains definitions.old.items definitions.new.items }
{
    let mut has_changed = true;
    while has_changed {
        has_changed = false;
        for &entry in types {
            has_changed |= add_one(definitions, entry.path.id(), has_ghost_fields(entry.item));
        }
    }
}

fn add_one(definitions: &mut Definitions, id: ItemId, has_ghosts: bool) -> bool
    requires { HasItem definitions.old.items id }
    ensures { Gains definitions.old.items definitions.new.items }
{
    let item = definitions.items().present(id);
    let missing = first_missing(definitions.items(), item);
    if missing.is_none() && !lacks_invariants(definitions.items(), item, has_ghosts) {
        return false;
    }

    let mut draft = item.draft();
    match missing {
        Some(trait_id) => draft.add_default_only(trait_id),
        None => draft.keep_invariants(),
    }
    let edited = item.edited(draft);
    definitions.put(edited);
    true
}

/// A type that holds an impl itself is trusted to use its fields with that one.
fn first_missing(items: &Items, item: &Item) -> Option<ItemId> {
    let ItemKind::Type(definition) = item.kind() else {
        return None;
    };
    if item.generics().parameters().is_empty() {
        return None;
    }

    for index in 0..item.own_table().len() {
        for &trait_id in traits::proved::default_only(
            items,
            item.own_table(),
            Ty::from_index(index),
        ) {
            if !definition.default_only().contains(&trait_id) && !holds_impl(item, trait_id) {
                return Some(trait_id);
            }
        }
    }
    None
}

fn lacks_invariants(items: &Items, item: &Item, has_ghosts: bool) -> bool {
    let ItemKind::Type(own) = item.kind() else {
        return false;
    };
    if own.keeps_invariants()
        || own.proof_view() == ProofView::Custom
        || item.generics().parameters().is_empty()
    {
        return false;
    }

    let table = item.own_table();
    for index in 0..table.len() {
        let ty = Ty::from_index(index);
        if let Head::Named(id) = table.head_at(ty)
            && let Some(inner) = items.find(id)
            && needs_keeping(inner, item, has_ghosts)
            && table.any_part(ty, |part| matches!(table.head_at(part), Head::Parameter(_)))
        {
            return true;
        }
    }
    false
}

/// Ghost fields beside another crate's model need it too, since no proof can see how that is read.
fn needs_keeping(inner: &Item, holder: &Item, has_ghosts: bool) -> bool {
    let ItemKind::Type(it) = inner.kind() else {
        return false;
    };
    it.keeps_invariants()
        || has_ghosts && it.proof_view() == ProofView::Modeled && inner.krate() != holder.krate()
}

fn holds_impl(item: &Item, trait_id: ItemId) -> bool {
    for parameter in item.generics().parameters() {
        if matches!(parameter, Parameter::Witness(bound) if trait_of(item.own_table().head_at(*bound)) == Some(trait_id))
        {
            return true;
        }
    }
    false
}

pub(crate) fn any_lacks_default_only(
    pool: &pool::Pool,
    items: &Items,
    types: &[&crate::collect::Declared<'_>],
) -> bool {
    pool.map(types, |entry| {
        lacks_one(items, entry.path.id(), has_ghost_fields(entry.item))
    })
    .contains(&true)
}

fn lacks_one(items: &Items, id: ItemId, has_ghosts: bool) -> bool {
    let Some(item) = items.find(id) else {
        return false;
    };
    first_missing(items, item).is_some() || lacks_invariants(items, item, has_ghosts)
}
