// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checking the shapes that [`BoundRef`](crate::BoundRef) and its kin count on.

mod constants;
mod earlier;
mod families;
mod items;
mod kept;
mod layouts;
mod library;
mod local_index;
mod made;
mod members;
mod naming;
mod recent;
mod scopes;
mod search;
mod settled;
mod strict;
mod tested;
mod view;
mod worlds;

ghost { from Rattle.types.specs.Arity use IsBoundIfAny };
ghost { from Rattle.types.specs.Internal.Formed use IsFormed };
ghost { from Rattle.types.specs.Internal.Handles use IsStrictlyKinded };
ghost { from Rattle.types.specs.Closure.Mentions use bound_of, witness_of };
ghost {
  from Rattle.types.specs.Closure.Shapes use
    AreWellFormed, HasFuture, HasHiddenImpl, HasHiddenImpls, IsTraitImpl, IsWellFormed,
    IsWitnessIfImpl, NamesWitnesses, is_returned_impl
};
ghost { from Rattle.types.specs.Checks.Strict use AreStrict };
ghost { from Rattle.types.specs.Views use AreKindedItems, world_of };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use OnOk };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::closed::Sort;
use crate::closed::arity::{has_child, is_bound};
use crate::{Flaw, Head, Item, ItemKind, Items, Parameter, Part, Table, Ty};
use base::ItemId;
pub use earlier::Earlier;
pub use items::{extends, fits_its_trait, is_kinded};
pub use kept::KeptMarks;
pub use layouts::fits_families;
pub use library::tuple_drop;
pub use local_index::{LocalIndex, first_positions};
pub use made::{covers_fields, holds_witnesses, keeps_promise};
pub use scopes::In;
pub use settled::{is_settled_item, names_its_bounds};
use strict::is_strict;
pub use tested::Tested;
pub use view::{View, lifetime_count, parameter_count, parts_of, real_count, trait_in};
pub use worlds::may_come_first;

/// It gives the first item that isn't.
pub(crate) fn check_all(items: &Items) -> Result<(), ItemId>
    ensures { OnOk result (AreWellFormed items.now) }
{
    for library in items.libraries() {
        check_each(items, library.items())?;
    }
    check_each(items, items.added())?;
    Ok(())
}

/// The same, for kinds and for exact counts.
pub(crate) fn check_kinds(items: &Items) -> Result<(), ItemId>
    ensures { OnOk result (AreKindedItems items.now × AreStrict (world_of items.now [])) }
{
    for library in items.libraries() {
        check_kinds_of(items, library.items())?;
    }
    check_kinds_of(items, items.added())?;
    Ok(())
}

pub(crate) fn check_formed(items: &Items, item: &Item) -> Result<(), Flaw>
    ensures { OnOk result (IsFormed items.now item.now) }
{
    if !is_well_formed(items, item) {
        return Err(Flaw::Dangling);
    }
    let view = View::new(items, &[]);
    if !is_kinded(view, item) || !is_strict(view, item) {
        return Err(Flaw::IllKinded);
    }
    Ok(())
}

fn check_kinds_of(items: &Items, listed: &[Item]) -> Result<(), ItemId>
    ensures { OnOk result (All (IsStrictlyKinded items.now) listed.now) }
{
    for item in listed {
        let view = View::new(items, &[]);
        if !is_kinded(view, item) || !is_strict(view, item) {
            return Err(item.id());
        }
    }
    Ok(())
}

fn check_each(items: &Items, listed: &[Item]) -> Result<(), ItemId>
    ensures { OnOk result (All (IsWellFormed items.now) listed.now) }
{
    for item in listed {
        if !is_well_formed(items, item) {
            return Err(item.id());
        }
    }
    Ok(())
}

fn is_well_formed(items: &Items, item: &Item) -> bool
    ensures { IsTrue result → IsWellFormed items.now item.now }
{
    let table = item.table();
    if !names_witnesses(items, table) || !has_bounds(table, item.generics().parameters()) {
        return false;
    }
    match item.kind() {
        ItemKind::Trait(it) => {
            has_parts(table, it.parts()) && !item.generics().parameters().is_empty()
        }
        ItemKind::Function(it) => {
            has_child(table, it.ty()) && (!it.is_async() || has_future(items, item.id()))
        }
        ItemKind::Impl(it) => match it.implements() {
            Some(header) => {
                is_bound(table, header)
                    && (stands_for_an_impl(item) || has_hidden_impls(items, item, header))
            }
            None => true,
        },
        _ => true,
    }
}

fn has_future(items: &Items, function: ItemId) -> bool
    ensures { IsTrue result → HasFuture items.now function }
{
    let future = function.child("future");
    items.has(future, Sort::Data) && is_trait_impl(items, future.child("impl-Future"))
}

pub(crate) fn stands_for_an_impl(item: &Item) -> bool
    ensures { result ≡ is_returned_impl item.now.kind }
{
    match item.kind() {
        ItemKind::Impl(it) => matches!(it.origin(), crate::Origin::Opaque(_)),
        _ => false,
    }
}

fn has_hidden_impls(items: &Items, item: &Item, header: Ty) -> bool
    ensures { IsTrue result → HasHiddenImpls items.now item.now header }
{
    if item.table().has(header)
        && let Head::Bound { trait_id, .. } = item.table().head_at(header)
        && let Some(declared) = items.find(trait_id)
        && let ItemKind::Trait(it) = declared.kind()
    {
        return has_each_hidden_impl(items, item.id(), it.parts());
    }
    false
}

fn has_each_hidden_impl(items: &Items, owner: ItemId, parts: &[Part]) -> bool
    ensures { IsTrue result → All (λ it. HasHiddenImpl items.now owner it) parts.now }
{
    for it in parts {
        if !has_hidden_impl(items, owner, it) {
            return false;
        }
    }
    true
}

fn has_hidden_impl(items: &Items, owner: ItemId, part: &Part) -> bool
    ensures { IsTrue result → HasHiddenImpl items.now owner part.now }
{
    let Part::Family(id) = part else {
        return true;
    };
    match items.find(*id) {
        Some(family) => is_trait_impl(items, owner.child(family.name())),
        None => false,
    }
}

fn names_witnesses(items: &Items, table: &Table) -> bool
    ensures { IsTrue result → NamesWitnesses items.now table.now }
{
    for index in 0..table.len() {
        if !is_witness_if_impl(items, table.head_at(Ty::from_index(index))) {
            return false;
        }
    }
    true
}

fn is_witness_if_impl(items: &Items, head: Head) -> bool
    ensures { IsTrue result → IsWitnessIfImpl items.now head }
{
    match head {
        Head::Impl(id) => is_trait_impl(items, id),
        _ => true,
    }
}

fn is_trait_impl(items: &Items, id: ItemId) -> bool
    ensures { IsTrue result → IsTraitImpl items.now id }
{
    let Some(item) = items.find(id) else {
        return false;
    };
    matches!(item.kind(), ItemKind::Impl(it) if it.implements().is_some())
}

fn has_bounds(table: &Table, parameters: &[Parameter]) -> bool
    ensures { IsTrue result → All (λ it. IsBoundIfAny table.now (bound_of it)) parameters.now }
{
    for it in parameters {
        if let Parameter::Witness(bound) = it
            && !is_bound(table, *bound)
        {
            return false;
        }
    }
    true
}

fn has_parts(table: &Table, parts: &[Part]) -> bool
    ensures { IsTrue result → All (λ it. IsBoundIfAny table.now (witness_of it)) parts.now }
{
    for it in parts {
        if let Part::Witness(bound) = it
            && !is_bound(table, *bound)
        {
            return false;
        }
    }
    true
}
