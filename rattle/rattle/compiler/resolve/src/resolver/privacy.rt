// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an impl may do with private types and traits.

use crate::definitions::supertraits::push_supertraits;
use crate::names::Target;
use crate::{Definitions, Error};
use base::ItemId;
use types::{Head, Item, ItemKind, Origin, Table, Ty, Visibility};

pub(super) fn check_privacy(definitions: &Definitions, item: &Item) -> Result<(), Error> {
    let Some((trait_id, parts)) = written_bound(item) else {
        return Ok(());
    };
    if item.is_named_impl() && is_sealed(definitions, trait_id) {
        return Err(Error::SealedTrait);
    }

    // Whoever can name an impl's header can name its associated types.
    for &limit in &private_to(definitions, item.table(), chosen(item.table(), parts, true)) {
        if !is_any_inside(definitions, &limits_of_header(definitions, item), limit) {
            return Err(Error::PrivateInPublic);
        }
    }
    Ok(())
}

/// A written impl's trait, with its arguments and associated types.
fn written_bound(item: &Item) -> Option<(ItemId, &[Ty])> {
    let table = item.table();
    if let ItemKind::Impl(it) = item.kind()
        && it.origin() == Origin::Written
        && let Some(bound) = it.implements()
        && table.has(bound)
        && let Head::Bound { trait_id, .. } = table.head_at(bound)
    {
        return Some((trait_id, table.children_at(bound)));
    }
    None
}

/// Either the associated types, or the arguments.
fn chosen(table: &Table, parts: &[Ty], are_associated: bool) -> Vec<Ty> {
    let mut all = Vec::new();
    for &part in parts {
        if table.has(part) && matches!(table.head_at(part), Head::Binding(_)) == are_associated {
            all.push(part);
        }
    }
    all
}

/// A generic associated type's hidden impl goes by the impl that it is written in.
fn limits_of_header(definitions: &Definitions, item: &Item) -> Vec<ItemId> {
    let id = match definitions.home(item.id()) {
        Some(home) => home.owner.unwrap_or(item.id()),
        None => item.id(),
    };
    if let Some(outer) = definitions.items().find(id)
        && let Some((trait_id, parts)) = written_bound(outer)
    {
        let mut modules = private_to(
            definitions,
            outer.table(),
            chosen(outer.table(), parts, false),
        );
        modules.extend(limit_of(definitions, trait_id));
        return modules;
    }
    Vec::new()
}

fn is_any_inside(definitions: &Definitions, modules: &[ItemId], outer: ItemId) -> bool {
    for &module in modules {
        if definitions
            .names()
            .can_see(module, Visibility::Within(outer))
        {
            return true;
        }
    }
    false
}

/// For each type and trait in these terms that isn't public, the module that it is private to.
fn private_to(definitions: &Definitions, table: &Table, mut pending: Vec<Ty>) -> Vec<ItemId> {
    let mut modules = Vec::new();
    while let Some(ty) = pending.pop() {
        if table.has(ty) && !matches!(table.head_at(ty), Head::Impl(_) | Head::BuiltIn(_)) {
            if let Head::Named(id) | Head::Bound { trait_id: id, .. } = table.head_at(ty) {
                modules.extend(limit_of(definitions, id));
            }
            pending.extend_from_slice(table.children_at(ty));
        }
    }
    modules
}

fn limit_of(definitions: &Definitions, id: ItemId) -> Option<ItemId> {
    match definitions.items().find(id)?.visibility() {
        Visibility::Within(module) if definitions.is_local(id) => Some(module),
        _ => None,
    }
}

/// Whether another crate's trait has a supertrait that only that crate can name. Its author then expects
/// to know all of its impls.
fn is_sealed(definitions: &Definitions, trait_id: ItemId) -> bool {
    let Some(declared) = definitions.items().find(trait_id) else {
        return false;
    };
    let mut pending = Vec::new();
    if !definitions.is_local(trait_id) {
        push_supertraits(declared, &mut pending);
    }
    let mut seen = walk::Seen::new();
    while let Some(id) = pending.pop() {
        if seen.is_new(id)
            && let Some(supertrait) = definitions.items().find(id)
            && supertrait.krate() == declared.krate()
        {
            if !has_name(definitions, id) {
                return true;
            }
            push_supertraits(supertrait, &mut pending);
        }
    }
    false
}

/// An interface has only the names that a path from its root reaches.
fn has_name(definitions: &Definitions, id: ItemId) -> bool {
    for binding in definitions.names().all() {
        if binding.target == Target::Item(id) && binding.name.as_str() != "_" {
            return true;
        }
    }
    false
}
