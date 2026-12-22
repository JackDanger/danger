// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lifetimes that bound a returned `impl Trait`.

ghost { from Rattle.resolve.specs.Terms use HaveTheirTraits };
ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits };

use crate::scope::impl_types_in;
use syntax::{Bound, Type};
use types::{Item, ItemKind, Lifetime, Receiver, Table, Ty};

/// Lets callers rely on the promise, unless a `use<..>` left its lifetime out. The first item is the type.
pub(crate) fn record_promised(
    items: &mut Vec<Item>,
    promised: Option<Lifetime>,
    captured: &[Lifetime],
)
    ensures {
        (known : _) → HaveTheirTraits known items.old → HaveTheirTraits known items.new
    }
{
    if let Some(lifetime) = promised
        && (lifetime == Lifetime::Static || captured.contains(&lifetime))
        && !items.is_empty()
    {
        let recorded = with_promised(&items[0], lifetime);
        items[0] = recorded;
    }
}

fn with_promised(item: &Item, promised: Lifetime) -> Item
    ensures { (items : _) → HasItsTraits items item.now → HasItsTraits items result }
{
    let mut draft = item.draft();
    draft.set_promised(promised);
    item.edited(draft)
}

/// `written` is the function's result, and `position` says which of its returned types is meant.
pub fn promised_lifetimes(function: &Item, written: Type<'_>, position: usize) -> Vec<Lifetime> {
    let mut all = Vec::new();
    if let Some(&(_, bounds)) = impl_types_in(written).get(position) {
        for index in 0..bounds.len() {
            if let Bound::Lifetime(name) = bounds.element(index) {
                all.extend(named_in_result(function, name.as_str()));
            }
        }
    }
    all
}

fn named_in_result(function: &Item, written: &str) -> Option<Lifetime> {
    let (name, declared) = (written.strip_prefix("'")?, function.generics().lifetimes());
    if name == "static" {
        return Some(Lifetime::Static);
    } else if name == "_" {
        return elided_in_result(function);
    }

    for index in 0..declared.len() {
        if declared[index].as_str() == name {
            return Some(Lifetime::Declared(u32::try_from(index).ok()?));
        }
    }
    None
}

/// It is `None` unless that is the receiver's lifetime, or the parameters' only one.
fn elided_in_result(function: &Item) -> Option<Lifetime> {
    let (table, ItemKind::Function(signature)) = (function.table(), function.kind()) else {
        return None;
    };
    let ty = signature.ty();
    if !table.has(ty) {
        return None;
    }

    let inputs = table.children_at(ty).get(1..)?;
    let first = *inputs.first()?;
    if matches!(signature.receiver(), Some(Receiver::Reference(_))) && table.has(first) {
        return table.lifetimes_at(first).first().copied();
    }
    only_lifetime(table, inputs.to_vec())
}

fn only_lifetime(table: &Table, mut pending: Vec<Ty>) -> Option<Lifetime> {
    let mut found = None;
    while let Some(ty) = pending.pop() {
        if !table.has(ty) {
            return None;
        }
        pending.extend_from_slice(table.children_at(ty));
        for &lifetime in table.lifetimes_at(ty) {
            if matches!(lifetime, Lifetime::Declared(_)) {
                if found.is_some() && found != Some(lifetime) {
                    return None;
                }
                found = Some(lifetime);
            }
        }
    }
    found
}
