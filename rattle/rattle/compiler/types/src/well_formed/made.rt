// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests of the tables and items that are made for one check.

ghost { from Rattle.types.specs.Internal.Viewing use seen };
ghost {
  from Rattle.types.specs.Checks.Kinds use CoversFields, HoldsWitnesses, IsPlain, IsPromise, shows
};
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Lists use sum_by };
ghost { from RattleLemmas.Options use IsSomeAnd };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use super::scopes::In;
use super::view::{View, parameter_count, trait_in};
use crate::{Head, Item, ItemKind, Sort, Table, Ty, Variant};

/// `table` is a copy of the impl's, with more types.
pub fn keeps_promise<'a>(
    view: View<'a>,
    table: &'a Table,
    item: &'a Item,
    bound: Ty,
    given: Ty,
) -> bool
    requires { Has table.now given }
    ensures { IsTrue result ↔ IsPromise (seen view) table.now item.now bound given }
{
    let at = In::new(view, table, item.generics());
    let (Some(wanted), Some(shown)) = (trait_in(table, bound), at.shows(given)) else {
        return false;
    };
    shown == wanted && view.is_plain(wanted) && at.is_bound(bound) && at.is_scope()
}

pub fn holds_witnesses<'a>(view: View<'a>, holder: &'a Item) -> bool
    ensures { IsTrue result ↔ HoldsWitnesses (seen view) holder.now }
{
    let ItemKind::Impl(it) = holder.kind() else {
        return false;
    };
    let at = In::new(view, holder.table(), holder.generics());
    holder.has_its_types()
        && at.is_scope()
        && at.asks_plainly(parameter_count(holder))
        && show_plain_traits(view, holder, it.witnesses())
}

fn show_plain_traits<'a>(view: View<'a>, holder: &'a Item, witnesses: &[(u32, Ty)]) -> bool
    requires { All (λ it. Has holder.now.table it.1) witnesses.now }
    ensures {
        IsTrue result
        ↔ All
            (λ it.
              IsSomeAnd
                (shows (seen view) holder.now.table holder.now.generics it.1)
                (IsPlain (seen view)))
            witnesses.now
    }
{
    let at = In::new(view, holder.table(), holder.generics());
    for it in witnesses {
        if !matches!(at.shows(it.1), Some(shown) if view.is_plain(shown)) {
            return false;
        }
    }
    true
}

pub fn covers_fields(view: View<'_>, extended: &Item) -> bool
    ensures { IsTrue result → CoversFields (seen view) extended.now }
{
    if let ItemKind::Impl(it) = extended.kind()
        && let Some(original) = view.find(extended.id())
        && let ItemKind::Impl(written) = original.kind()
        && extended.table().has(it.self_ty())
        && let Head::Named(id) = extended.table().head_at(it.self_ty())
        && let Some(data) = view.find_a(Sort::Data, id)
        && let ItemKind::Type(definition) = data.kind()
    {
        return have_room(
            written.witnesses().len(),
            definition.variants(),
            it.witnesses().len(),
        );
    }
    false
}

/// Whether all the fields fit between these two positions.
fn have_room(first: usize, variants: &[Variant], end: usize) -> bool
    ensures { IsTrue result → first + sum_by (λ it. length it.fields) variants.now ≤ end }
{
    if first > end {
        return false;
    }
    let mut next = first;
    for it in variants {
        if it.fields().len() > end - next {
            return false;
        }
        next += it.fields().len();
    }
    true
}
