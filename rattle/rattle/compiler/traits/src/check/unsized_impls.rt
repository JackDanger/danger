// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl for `str` or `[T]`. It meets no bound, so only its members are held to its trait's.

ghost { from Rattle.types.specs.Closure.Closed use AreKnown, HasItsTypes };
ghost { from Rattle.types.specs.Known use IsIn, IsTrait };
ghost { from Rattle.types.specs.Table use Has, HasAny };

use super::methods::{member_named, members};
use crate::Error;
use crate::bounds::are_alike;
use base::{ItemId, checked};
use types::{
    Access, Head, Implementation, Initializer, Item, ItemKind, Items, Parameter, Part, Table, Ty,
};
use walk::Preorder;

pub(super) fn check_unsized_impl(items: &Items, item: &Item) -> Result<(), (ItemId, Error)>
    requires { IsIn items.now item.now }
{
    if let ItemKind::Impl(it) = item.kind()
        && let Some(trait_id) = it.unsized_trait()
        && !item.is_impl_for_dyn()
        && let Some(declared) = items.find_known(trait_id)
        && let ItemKind::Trait(_) = declared.kind()
    {
        let shared = item.own_table().head_at(it.self_ty());
        return check_members(items, item, trait_id, shared);
    }
    Ok(())
}

/// Such an impl can't give an associated type. The first part is `Self`.
fn first_type(parts: &[Part]) -> Option<u32> {
    for index in 1..parts.len() {
        if matches!(&parts[index], Part::Type(_)) {
            return Some(checked::to_u32(index));
        }
    }
    None
}

fn first_missing(items: &Items, item: &Item, declared: &[ItemId]) -> Option<ItemId>
    requires item { IsIn items.now item.now }
    requires declared { AreKnown items.now declared.now }
{
    for &member in declared {
        let in_trait = items.known(member);
        if is_required(in_trait)
            && member_named(items, item.id(), members(item), in_trait.name()).is_none()
        {
            return Some(member);
        }
    }
    None
}

/// A method may be left out if it needs `Self` to have a size, as a bound of its own on `Self` may.
fn is_required(declared: &Item) -> bool
    requires { HasItsTypes declared.now }
{
    match (declared.constant(), declared.kind()) {
        (Some((_, initializer)), _) => matches!(initializer, Initializer::Required),
        (None, ItemKind::Function(signature)) => {
            matches!(signature.implementation(), Implementation::Required)
                && declared.generics().maybe_sized().contains(&0)
                && !bounds_self(declared)
        }
        _ => false,
    }
}

fn bounds_self(method: &Item) -> bool
    requires { HasItsTypes method.now }
{
    let (inherited, mut position) = (method.generics().inherited(), 0u32);
    for parameter in method.generics().parameters() {
        if position >= inherited
            && let Parameter::Witness(bound) = parameter
            && starts_with_self(method.table(), *bound)
        {
            return true;
        }
        position = position.saturating_add(1);
    }
    false
}

fn starts_with_self(table: &Table, ty: Ty) -> bool
    requires { Has table.now ty }
{
    let parts = table.children_at(ty);
    !parts.is_empty() && table.head_at(parts[0]) == Head::Parameter(0)
}

/// `shared` is the head of `&Self`.
fn check_members(
    items: &Items,
    item: &Item,
    trait_id: ItemId,
    shared: Head,
) -> Result<(), (ItemId, Error)>
    requires item { IsIn items.now item.now }
    requires is_trait { IsTrait items.now trait_id }
{
    let of_trait = items.known_trait(trait_id);
    if of_trait.has_contracts() {
        return Err((item.id(), Error::UnheldContracts));
    }
    if let Some(index) = first_type(of_trait.parts()) {
        return Err((item.id(), Error::MissingType(index)));
    }
    if let Some(member) = first_missing(items, item, of_trait.methods()) {
        return Err((item.id(), Error::MissingMethod(member)));
    }
    if let Some(member) = first_missing(items, item, of_trait.constants()) {
        return Err((item.id(), Error::MissingMethod(member)));
    }

    for &member in members(item) {
        let in_impl = items.known(member);
        let method = member_named(items, trait_id, of_trait.methods(), in_impl.name());
        let constant = member_named(items, trait_id, of_trait.constants(), in_impl.name());
        let Some(declared) = method.or(constant) else {
            return Err((member, Error::NotInTrait));
        };
        if !fits(items.known(declared), in_impl, shared) {
            return Err((member, Error::SignatureMismatch(declared)));
        }
    }
    Ok(())
}

/// Whether the types agree wherever the trait's doesn't depend on what the impl is for.
fn fits(in_trait: &Item, in_impl: &Item, shared: Head) -> bool
    requires { HasItsTypes in_trait.now × HasItsTypes in_impl.now }
{
    let (Some(expected), Some(found)) = (type_of(in_trait), type_of(in_impl)) else {
        return false;
    };
    if in_trait.constant().is_some() != in_impl.constant().is_some() {
        return false;
    }
    let (declared, written) = (in_trait.table(), in_impl.table());
    let inherited = in_trait.generics().inherited();
    let mut pairs = Preorder::new((expected, found));
    while let Some((wanted, given)) = pairs.next() {
        let (head, other) = (declared.head_at(wanted), written.head_at(given));
        if let Some(place) = own_type(in_trait, head) {
            if own_type(in_impl, other) != Some(place) {
                return false;
            }
            continue;
        }
        if head == Head::Reference(Access::Shared) && starts_with_self(declared, wanted) {
            if other != shared {
                return false;
            }
            continue;
        }
        if is_open(head) || is_projection(other) || may_take_a_form(declared, wanted, inherited) {
            continue;
        }
        let (parts, others) = (declared.children_at(wanted), written.children_at(given));
        if !are_alike(head, other) || parts.len() != others.len() {
            return false;
        }
        pairs.enter_pairs(parts, others);
    }
    true
}

/// A trait may keep a constant as a method.
fn type_of(member: &Item) -> Option<Ty>
    requires { HasItsTypes member.now }
    ensures { HasAny member.now.table result }
{
    match member.constant_ty() {
        Some(ty) => Some(ty),
        None => member.ty(),
    }
}

/// Its place among the member's own parameters, if it is one of those and not a witness.
fn own_type(member: &Item, head: Head) -> Option<u32> {
    let Head::Parameter(index) = head else {
        return None;
    };
    match member.generics().parameters().get(index as usize)? {
        Parameter::Witness(_) => None,
        _ => index.checked_sub(member.generics().inherited()),
    }
}

fn is_open(head: Head) -> bool {
    matches!(head, Head::Parameter(_)) || is_projection(head)
}

fn is_projection(head: Head) -> bool {
    matches!(head, Head::Part(_) | Head::Apply(_))
}

/// A pointer to `Self`, or to another of the trait's types, is another type if that has no size.
fn may_take_a_form(table: &Table, ty: Ty, inherited: u32) -> bool
    requires { Has table.now ty }
{
    if matches!(table.head_at(ty), Head::Function { .. }) {
        return false;
    }
    for &part in table.children_at(ty) {
        match table.head_at(part) {
            Head::Parameter(index) if index < inherited => return true,
            Head::Part(_) | Head::Apply(_) => return true,
            _ => {}
        }
    }
    false
}
