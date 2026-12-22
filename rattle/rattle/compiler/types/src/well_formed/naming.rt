// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The test that an impl's members are found by name and owner, not by the hash of a path alone.

ghost { from Rattle.types.specs.Internal.Viewing use seen };
ghost { from Rattle.types.specs.Items use name_of };
ghost { from Rattle.types.specs.Closure.Mentions use constants_of, members_of, methods_of };
ghost {
  from Rattle.types.specs.Naming use
    FindsConstant, FindsHiddenImpl, FindsItsMembers, FindsMembers, FindsMethod, constant_owner,
    owner_of
};
ghost { from Rattle.types.types use item-signature-Owner as Owner };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use super::view::{View, parts_of};
use crate::family::outer_impl;
use crate::{Item, ItemKind, Owner, Part};
use base::ItemId;

pub(super) fn finds_its_members(view: View<'_>, item: &Item) -> bool
    ensures { IsTrue result ↔ FindsItsMembers (seen view) item.now }
{
    if let Some(id) = view.impl_shows(item.id())
        && let Some(outer) = view.find(id)
    {
        return finds_members(view, item, outer);
    }
    true
}

fn finds_members(view: View<'_>, item: &Item, outer: &Item) -> bool
    ensures { IsTrue result ↔ FindsMembers (seen view) item.now outer.now }
{
    finds_methods(view, item, methods_of(outer))
        & finds_constants(view, item, constants_of(outer))
        & finds_hidden_impls(view, item, parts_of(outer))
}

fn finds_methods(view: View<'_>, item: &Item, methods: &[ItemId]) -> bool
    ensures { IsTrue result ↔ All (FindsMethod (seen view) item.now) methods.now }
{
    for it in methods {
        if !finds_method(view, item, *it) {
            return false;
        }
    }
    true
}

fn finds_method(view: View<'_>, item: &Item, id: ItemId) -> bool
    ensures { IsTrue result ↔ FindsMethod (seen view) item.now id }
{
    if let Some(declared) = view.find(id)
        && let Some(found) = view.find(item.id().child(declared.name()))
    {
        return !members_of(item).contains(&item.id().child(declared.name()))
            || has_name_of(found, declared) && is_in_impl(found, item.id());
    }
    true
}

fn finds_constants(view: View<'_>, item: &Item, constants: &[ItemId]) -> bool
    ensures { IsTrue result ↔ All (FindsConstant (seen view) item.now) constants.now }
{
    for it in constants {
        if !finds_constant(view, item, *it) {
            return false;
        }
    }
    true
}

fn finds_constant(view: View<'_>, item: &Item, id: ItemId) -> bool
    ensures { IsTrue result ↔ FindsConstant (seen view) item.now id }
{
    if let Some(declared) = view.find(id)
        && let Some(found) = view.find(item.id().child(declared.name()))
    {
        return !has_name_of(found, declared) || is_constant_in(found, item.id());
    }
    true
}

fn finds_hidden_impls(view: View<'_>, item: &Item, parts: &[Part]) -> bool
    ensures { IsTrue result ↔ All (FindsHiddenImpl (seen view) item.now) parts.now }
{
    for it in parts {
        if !finds_hidden_impl(view, item, it) {
            return false;
        }
    }
    true
}

fn finds_hidden_impl(view: View<'_>, item: &Item, part: &Part) -> bool
    ensures { IsTrue result ↔ FindsHiddenImpl (seen view) item.now part.now }
{
    if let Part::Family(id) = *part
        && let Some(family) = view.find(id)
        && let Some(found) = view.find(item.id().child(family.name()))
    {
        return has_name_of(found, family)
            && matches!(outer_impl(family, found), Some(own) if own == item.id());
    }
    true
}

fn methods_of(item: &Item) -> &[ItemId]
    ensures { result.now ≡ methods_of item.now.kind }
{
    match item.kind() {
        ItemKind::Trait(it) => it.methods(),
        _ => &[],
    }
}

fn constants_of(item: &Item) -> &[ItemId]
    ensures { result.now ≡ constants_of item.now.kind }
{
    match item.kind() {
        ItemKind::Trait(it) => it.constants(),
        _ => &[],
    }
}

fn members_of(item: &Item) -> &[ItemId]
    ensures { result.now ≡ members_of item.now.kind }
{
    match item.kind() {
        ItemKind::Impl(it) => it.members(),
        _ => &[],
    }
}

fn has_name_of(found: &Item, declared: &Item) -> bool
    ensures { IsTrue result ↔ (name_of found.now ≡ name_of declared.now) }
{
    found.name() == declared.name()
}

fn is_in_impl(found: &Item, impl_id: ItemId) -> bool
    ensures { IsTrue result ↔ (owner_of found.now ≡ Some (Owner.Impl impl_id)) }
{
    matches!(owner_of(found), Some(Owner::Impl(id)) if id == impl_id)
}

fn is_constant_in(found: &Item, impl_id: ItemId) -> bool
    ensures { IsTrue result ↔ (constant_owner found.now ≡ Some (Owner.Impl impl_id)) }
{
    matches!(constant_owner(found), Some(Owner::Impl(id)) if id == impl_id)
}

fn constant_owner(item: &Item) -> Option<Owner>
    ensures { result ≡ constant_owner item.now }
{
    match item.constant() {
        Some((owner, _)) => Some(owner),
        None => owner_of(item),
    }
}

fn owner_of(item: &Item) -> Option<Owner>
    ensures { result ≡ owner_of item.now }
{
    match item.kind() {
        ItemKind::Function(it) => Some(it.owner()),
        _ => match item.constant() {
            Some((owner, _)) => Some(owner),
            None => None,
        },
    }
}
