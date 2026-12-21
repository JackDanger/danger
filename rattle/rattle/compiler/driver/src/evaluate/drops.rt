// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The `drop`s that a constant may run. One with no body only drops its type's fields, so it can be
//! lowered wherever those show.

use crate::batch::is_computable;
use crate::scope::Scope;
use base::ItemId;
use types::{Definition, Head, Item, ItemKind, Items, LangItem, Origin, Owner};

const DROP: &str = "drop";

/// The `drop` that MIR may lead to by naming this type, impl or method.
pub fn drop_for(scope: &Scope, id: ItemId) -> Option<ItemId> {
    let items = scope.definitions.items();
    let item = items.find(id)?;
    let owner = match item.kind() {
        ItemKind::Type(_) => impl_for(scope, Head::Named(id))?,
        ItemKind::Impl(_) => drop_impl(items, id)?,
        _ => impl_with(items, item)?,
    };
    Some(items.find_child(owner.id(), DROP)?.id())
}

/// Whether this is a `drop` that is written with a body.
pub fn is_destructor(items: &Items, id: ItemId) -> bool {
    matches!(dropped_by(items, id), Some(it) if it.has_destructor())
}

/// Whether this is a `drop` with no body, of a type that hides no field here. One that does anything
/// else, as `ManuallyDrop`'s does, is a `const fn`.
pub fn is_derivable_drop(items: &Items, id: ItemId) -> bool {
    matches!(dropped_by(items, id), Some(it) if !it.has_destructor() && shows_its_fields(it))
        && matches!(items.find(id), Some(it) if !is_computable(items, it))
}

fn dropped_by(items: &Items, id: ItemId) -> Option<&Definition> {
    if let Some(Head::Named(subject)) = impl_with(items, items.find(id)?)?.self_head()
        && let ItemKind::Type(definition) = items.find(subject)?.kind()
    {
        return Some(definition);
    }
    None
}

fn drop_impl(items: &Items, id: ItemId) -> Option<&Item> {
    if items.implemented_by(id)? != items.lang(LangItem::Drop)? {
        return None;
    }
    items.find(id)
}

fn impl_for(scope: &Scope, head: Head) -> Option<&Item> {
    let items = scope.definitions.items();
    for &id in scope.impls.for_head(items.lang(LangItem::Drop)?, head) {
        if let Some(found) = drop_impl(items, id)
            && found.self_head() == Some(head)
        {
            return Some(found);
        }
    }
    None
}

fn impl_with<'a>(items: &'a Items, drop: &Item) -> Option<&'a Item> {
    if let ItemKind::Function(signature) = drop.kind()
        && let Owner::Impl(owner) = signature.owner()
        && drop.name() == DROP
    {
        return drop_impl(items, owner);
    }
    None
}

fn shows_its_fields(definition: &Definition) -> bool {
    let variants = definition.variants();
    definition.origin() == Origin::Written
        && !variants.is_empty()
        && !variants.iter().any(|it| it.has_hidden_fields())
}
