// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The one check of an item's arities, from which the rest of inference proves its indices.

ghost {
  from Rattle.resolve.specs.Arities use
    AreBoundsOf, AreInScope, AreOnParameters, HasArities, HasArity, HasArityAt, HasEachArity,
    HasItsSlots, IsApplied, IsWhole, IsWithin, least_lifetimes, lifetimes_needed, parameters_needed,
    slot_count, slots_at
};
ghost { from Rattle.resolve.specs.Terms use HasData };
ghost { from Rattle.types.specs.Arity use least_children };
ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits, HasTraits };
ghost { from Rattle.types.specs.Checks.Kinds use lifetime_count, parameter_count };
ghost { from Rattle.types.specs.Known use Mentions };
ghost { from Rattle.types.specs.Layout.Lookup use item_at };
ghost { from Rattle.types.specs.Closure.Mentions use sort_of };
ghost { from Rattle.types.specs.Ranges use HasAll, count };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from Rattle.types.types use closed-Sort as Sort, item-ItemKind as ItemKind };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use OnOk };
ghost { from RattleLemmas.Tests use IsTrue };

use super::slot_count;
use crate::{Definitions, Error};
use base::ItemId;
use types::{Definition, Head, Item, ItemKind, Items, Lifetime, Outlives, Ty};

/// Only a damaged interface or a compiler bug can fail it.
pub(crate) fn check_arities(definitions: &Definitions, item: &Item) -> Result<(), Error>
    ensures { OnOk result (HasArities definitions.now.items item.now) }
{
    check_whole(definitions, item)?;
    if item.generics().parameters().len() > item.table().len() as usize {
        return Err(blame(definitions, item));
    }
    check_each(definitions, item)
}

fn blame(definitions: &Definitions, item: &Item) -> Error {
    if item.krate() == definitions.krate() {
        Error::Internal
    } else {
        Error::DamagedInterface
    }
}

fn check_each(definitions: &Definitions, item: &Item) -> Result<(), Error>
    ensures { OnOk result (HasEachArity definitions.now.items item.now) }
{
    for index in 0..item.table().len() {
        check_type(definitions, item, Ty::from_index(index))?;
    }
    Ok(())
}

fn check_type(definitions: &Definitions, item: &Item, ty: Ty) -> Result<(), Error>
    requires { Has item.now.table ty }
    ensures { OnOk result (HasArityAt definitions.now.items item.now ty) }
{
    let table = item.table();
    let (head, lifetimes, children) = (
        table.head_at(ty),
        table.lifetimes_at(ty),
        table.children_at(ty),
    );
    if !are_in_scope(item, lifetimes) || !has_enough(item, head, lifetimes.len(), children.len()) {
        return Err(blame(definitions, item));
    }
    check_applied(definitions, item, head, lifetimes.len(), children.len())
}

fn has_enough(item: &Item, head: Head, lifetimes: usize, children: usize) -> bool
    ensures {
        IsTrue result
        → (parameters_needed head ≤ parameter_count item.now)
          × (least_lifetimes head ≤ lifetimes)
          × (least_children head ≤ children)
    }
{
    if children < head.least_children() {
        return false;
    }
    match head {
        Head::Parameter(index) => (index as usize) < item.generics().parameters().len(),
        Head::Reference(_) => lifetimes > 0,
        _ => true,
    }
}

fn check_applied(
    definitions: &Definitions,
    item: &Item,
    head: Head,
    lifetimes: usize,
    children: usize,
) -> Result<(), Error>
    ensures { OnOk result (IsApplied definitions.now.items head lifetimes children) }
{
    let Head::Named(id) = head else {
        return Ok(());
    };
    let Some(named) = definitions.items().find(id) else {
        return Ok(());
    };

    check_whole(definitions, named)?;
    let generics = named.generics();
    if generics.lifetimes().len() != lifetimes || generics.parameters().len() != children {
        return Err(blame(definitions, item));
    }
    Ok(())
}

fn check_whole(definitions: &Definitions, item: &Item) -> Result<(), Error>
    ensures { OnOk result (IsWhole item.now) }
{
    if is_whole(item) {
        Ok(())
    } else {
        Err(blame(definitions, item))
    }
}

fn is_whole(item: &Item) -> bool
    ensures { IsTrue result → IsWhole item.now }
{
    has_its_bounds(item) & has_its_slots(item)
}

fn has_its_bounds(item: &Item) -> bool
    ensures { IsTrue result → AreBoundsOf item.now item.now.generics.outlives }
{
    for &bound in item.generics().outlives() {
        if !is_bound_of(item, bound) {
            return false;
        }
    }
    true
}

fn is_bound_of(item: &Item, bound: Outlives) -> bool
    ensures { IsTrue result → IsWithin (lifetime_count item.now) (count item.now.table) bound }
{
    match bound {
        Outlives::Lifetime { longer, shorter } => {
            is_in_scope(item, longer) && is_in_scope(item, shorter)
        }
        Outlives::Type(ty, shorter) => item.table().has(ty) && is_in_scope(item, shorter),
    }
}

fn has_its_slots(item: &Item) -> bool
    ensures {
        IsTrue result → (it : _) → item.now.kind ≡ ItemKind.«Type» it → HasItsSlots item.now it
    }
{
    let ItemKind::Type(it) = item.kind() else {
        return true;
    };
    it.variances().len() == slot_count(item)
        && it.drop_uses().len() == slot_count(item)
        && has_its_markers(item, it)
}

fn has_its_markers(item: &Item, definition: &Definition) -> bool
    ensures { IsTrue result → All (λ rule. AreOnParameters item.now rule.1) definition.now.markers }
{
    for rule in definition.markers() {
        if !are_on_parameters(item, rule.1.as_slice()) {
            return false;
        }
    }
    true
}

fn are_on_parameters(item: &Item, conditions: &[(u32, ItemId)]) -> bool
    ensures { IsTrue result → AreOnParameters item.now conditions.now }
{
    for it in conditions {
        if it.0 as usize >= item.generics().parameters().len() {
            return false;
        }
    }
    true
}

fn are_in_scope(item: &Item, lifetimes: &[Lifetime]) -> bool
    ensures { IsTrue result → AreInScope (lifetime_count item.now) lifetimes.now }
{
    for &it in lifetimes {
        if !is_in_scope(item, it) {
            return false;
        }
    }
    true
}

fn is_in_scope(item: &Item, lifetime: Lifetime) -> bool
    ensures { IsTrue result → lifetimes_needed lifetime ≤ lifetime_count item.now }
{
    match lifetime {
        Lifetime::Declared(index) => (index as usize) < item.generics().lifetimes().len(),
        _ => true,
    }
}

/// A type's head, lifetimes and children.
#[inline]
pub(super) fn open<'a>(item: &'a Item, ty: Ty) -> (Head, &'a [Lifetime], &'a [Ty])
    requires { Has item.now.table ty }
    ensures arity {
        (items : _)
        → HasEachArity items item.now
        → HasArity items item.now result.0 result.1.now result.2.now
    }
    ensures has { HasAll item.now.table result.2.now }
    ensures mentioned { Mentions item.now.table result.0 }
    ensures slots { slots_at item.now.table ty ≡ length result.1.now + length result.2.now }
    ensures few { (length result.1.now ≤ 4294967295) × (length result.2.now ≤ 4294967295) }
{
    let table = item.table();
    (
        table.head_at(ty),
        table.lifetimes_at(ty),
        table.children_at(ty),
    )
}

/// A parameter's slot, and its bound if it is a witness.
pub(super) fn parameter_at(items: &Items, item: &Item, ty: Ty) -> Option<(usize, Option<Ty>)>
    requires item { HasEachArity items.now item.now }
    requires has { Has item.now.table ty }
    ensures { IfSome result (λ it. (it.0 < slot_count item.now) × HasAny item.now.table it.1) }
{
    let (head, _lifetimes, _parts) = open(item, ty);
    let Head::Parameter(index) = head else {
        return None;
    };
    Some((
        super::slot_of_parameter(item, index),
        bound_at(item, index as usize),
    ))
}

fn bound_at(item: &Item, index: usize) -> Option<Ty>
    requires { index < parameter_count item.now }
    ensures { HasAny item.now.table result }
{
    let _table = item.own_table();
    match &item.generics().parameters()[index] {
        types::Parameter::Witness(bound) => Some(*bound),
        _ => None,
    }
}

/// A table starts with its parameters.
pub(super) fn parameters_of(item: &Item) -> Vec<Ty>
    requires { parameter_count item.now ≤ count item.now.table }
    ensures { HasAll item.now.table result }
{
    let mut all = Vec::new();
    for index in 0..base::checked::to_u32(item.generics().parameters().len()) {
        all.push(Ty::from_index(index));
    }
    all
}

pub(super) fn bounds_in(item: &Item) -> &[Outlives]
    requires { IsWhole item.now }
    ensures { AreBoundsOf item.now result.now }
{
    item.generics().outlives()
}

pub(super) fn definition_in(item: &Item) -> &Definition
    requires { sort_of item.now.kind ≡ Sort.Data }
    ensures kind { item.now.kind ≡ ItemKind.«Type» result.now }
    ensures slots { IsWhole item.now → HasItsSlots item.now result.now }
{
    let ItemKind::Type(it) = item.kind() else {
        unreachable!()
    };
    it
}

pub(super) fn data_item(items: &Items, id: ItemId) -> &Item
    requires { HasData items.now id }
    ensures found { item_at items.now id ≡ Some result.now }
    ensures is { (result.now.path.id ≡ id) × (sort_of result.now.kind ≡ Sort.Data) }
    ensures traits { HasTraits items.now → HasItsTraits items.now result.now }
{
    items.find(id).unwrap()
}
