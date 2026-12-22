// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The test that an impl's constants name parameters that have terms.

ghost { from Rattle.types.specs.Checks.Declarable use IsReadBy, NamesParameter };
ghost { from Rattle.types.specs.Internal.Settling use ReadsConstant, ReadsConstants };
ghost { from Rattle.types.specs.Internal.Viewing use seen };
ghost { from Rattle.types.specs.Checks.Kinds use IsScope };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use super::scopes::In;
use super::view::{View, parameter_count};
use crate::{Initializer, Item, ItemKind, Owner, Ty};
use base::ItemId;

pub(super) fn reads_constants(view: View<'_>, item: &Item) -> bool
    requires { IsScope (seen view) item.now.table item.now.generics }
    ensures { IsTrue result ↔ ReadsConstants (seen view) item.now }
{
    if let Some(id) = view.impl_shows(item.id())
        && let Some(outer) = view.find(id)
        && let ItemKind::Trait(it) = outer.kind()
    {
        return reads_each(view, item, it.constants());
    }
    true
}

fn reads_each(view: View<'_>, item: &Item, constants: &[ItemId]) -> bool
    requires { IsScope (seen view) item.now.table item.now.generics }
    ensures { IsTrue result ↔ All (ReadsConstant (seen view) item.now) constants.now }
{
    for it in constants {
        if !reads(view, item, *it) {
            return false;
        }
    }
    true
}

fn reads(view: View<'_>, item: &Item, declared: ItemId) -> bool
    requires { IsScope (seen view) item.now.table item.now.generics }
    ensures { IsTrue result ↔ ReadsConstant (seen view) item.now declared }
{
    if let Some(its) = view.find(declared)
        && let Some(member) = view.find(item.id().child(its.name()))
    {
        return is_read_by(view, item, member.constant());
    }
    true
}

fn is_read_by(view: View<'_>, item: &Item, constant: Option<(Owner, Initializer)>) -> bool
    requires { IsScope (seen view) item.now.table item.now.generics }
    ensures { IsTrue result ↔ IsReadBy (seen view) item.now constant }
{
    match constant {
        Some((_, Initializer::Parameter(index))) => names_parameter(view, item, index),
        Some((_, Initializer::Forwarded(other, index))) => {
            names_parameter(view, item, index) && view.find(other).is_some()
        }
        _ => true,
    }
}

fn names_parameter(view: View<'_>, item: &Item, index: u32) -> bool
    requires { IsScope (seen view) item.now.table item.now.generics }
    ensures { IsTrue result ↔ NamesParameter (seen view) item.now index }
{
    (index as u64) < parameter_count(item)
        && In::new(view, item.table(), item.generics()).has_term(Ty::from_index(index))
}
