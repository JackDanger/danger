// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure or an `async` block that mentions another closure's type assumes the bounds that the other does, so that it can call it.
//!
//! They hold of any such value, since its maker showed them and a closure's type never varies.

use base::ItemId;
use borrowck::Subject;
use types::{Head, Item, ItemKind, Lifetime, Outlives, Table, Ty};

/// One of a closure's impls, and what outlives which of its lifetimes.
pub(super) type Assumed = (ItemId, Subject, Lifetime);

/// `items` are those of one function's closures.
#[never_panics]
pub(super) fn pass_on_bounds(items: &[Item], bounds: &mut Vec<Assumed>) {
    let idle = keep_inherited(items, bounds);

    let mut next = 0usize;
    while let Some(bound) = bounds.get(next).copied() {
        if let Some(inner) = find(items, bound.0) {
            for outer in items {
                pass_on(bound, inner, outer, items, bounds);
            }
        }
        next = next.saturating_add(1);
    }

    for bound in std::mem::replace(bounds, Vec::new()) {
        if !is_only_for(bound, &idle, items) {
            bounds.push(bound);
        }
    }
}

/// A closure keeps a `'b: 'a` of its function's only if it assumes something of both. This gives the others.
#[never_panics]
fn keep_inherited(items: &[Item], bounds: &mut Vec<Assumed>) -> Vec<Assumed> {
    let mut idle = Vec::new();
    for item in items {
        for inherited in item.generics().outlives() {
            if let Outlives::Lifetime { longer, shorter } = *inherited
                && called_type(item).is_some()
            {
                let bound = (item.id(), Subject::Lifetime(longer), shorter);
                if !mentions(bounds, item.id(), longer) || !mentions(bounds, item.id(), shorter) {
                    idle.push(bound);
                } else if !bounds.contains(&bound) {
                    bounds.push(bound);
                }
            }
        }
    }
    idle
}

#[never_panics]
fn mentions(bounds: &[Assumed], owner: ItemId, lifetime: Lifetime) -> bool {
    for it in bounds {
        if it.0 == owner
            && (it.1 == Subject::Lifetime(lifetime) || it.2 == lifetime)
            && matches!(it.1, Subject::Lifetime(_))
        {
            return true;
        }
    }
    false
}

/// The borrow checker asks for those wherever that closure's type is, but no contract does.
#[never_panics]
fn is_only_for(bound: Assumed, idle: &[Assumed], items: &[Item]) -> bool {
    let (Some(outer), Subject::Lifetime(longer)) = (find(items, bound.0), bound.1) else {
        return false;
    };
    for it in idle {
        if let (Some(inner), Subject::Lifetime(its_longer)) = (find(items, it.0), it.1)
            && stands_for(longer, outer, its_longer, inner)
            && stands_for(bound.2, outer, it.2, inner)
        {
            return true;
        }
    }
    false
}

/// Whether one closure's header has another's type with `own` for `its`.
#[never_panics]
fn stands_for(own: Lifetime, outer: &Item, its: Lifetime, inner: &Item) -> bool {
    let (Some((general, head)), Some((_, own_head))) = (called_type(inner), called_type(outer))
    else {
        return false;
    };

    let (table, from) = (outer.table(), lifetimes_in(inner.table(), general));
    for position in 0..table.len() {
        let ty = Ty::from_index(position);
        if own_head != head
            && table.head_at(ty) == head
            && renamed(its, &from, &lifetimes_in(table, ty)) == Some(own)
        {
            return true;
        }
    }
    false
}

#[never_panics]
fn find(items: &[Item], id: ItemId) -> Option<&Item> {
    for item in items {
        if item.id() == id {
            return Some(item);
        }
    }
    None
}

#[never_panics]
fn pass_on(bound: Assumed, inner: &Item, outer: &Item, items: &[Item], bounds: &mut Vec<Assumed>) {
    let Some((general, head)) = called_type(inner) else {
        return;
    };
    let owners = assuming_with(outer, head, items);

    let table = outer.table();
    for position in 0..table.len() {
        let ty = Ty::from_index(position);
        if !owners.is_empty() && table.head_at(ty) == head {
            let (from, to) = (
                lifetimes_in(inner.table(), general),
                lifetimes_in(table, ty),
            );
            let longer = match bound.1 {
                Subject::Lifetime(it) => renamed(it, &from, &to).map(|new| Subject::Lifetime(new)),
                other => Some(other),
            };
            let (Some(longer), Some(shorter)) = (longer, renamed(bound.2, &from, &to)) else {
                continue;
            };
            for owner in &owners {
                if !bounds.contains(&(*owner, longer, shorter)) {
                    bounds.push((*owner, longer, shorter));
                }
            }
        }
    }
}

/// The items that assume a bound if this one mentions another closure's type. Those of a block assume the same.
#[never_panics]
fn assuming_with(item: &Item, other: Head, items: &[Item]) -> Vec<ItemId> {
    match (called_type(item), statements::block_of(item.path())) {
        (Some((_, own)), _) if own != other => vec![item.id()],
        (None, Some(block)) => items
            .iter()
            .filter(|it| statements::block_of(it.path()) == Some(block))
            .map(|it| it.id())
            .collect(),
        _ => Vec::new(),
    }
}

/// The `Self` of an impl that a call uses. Nothing asks a bound of the code that drops or clones.
#[never_panics]
fn called_type(item: &Item) -> Option<(Ty, Head)> {
    if let ItemKind::Impl(it) = item.kind()
        && super::CALLING_TRAITS.contains(&item.name())
    {
        let (table, ty) = (item.table(), it.self_ty());
        if table.has(ty) {
            return Some((ty, table.head_at(ty)));
        }
    }
    None
}

#[never_panics]
fn lifetimes_in(table: &Table, ty: Ty) -> Vec<Lifetime> {
    let (mut all, mut pending) = (Vec::new(), vec![ty]);
    while let Some(next) = pending.pop() {
        if table.has(next) {
            all.extend_from_slice(table.lifetimes_at(next));
            pending.extend_from_slice(table.children_at(next));
        }
    }
    all
}

#[never_panics]
fn renamed(lifetime: Lifetime, from: &[Lifetime], to: &[Lifetime]) -> Option<Lifetime> {
    if lifetime == Lifetime::Static {
        return Some(lifetime);
    }
    for (old, new) in from.iter().zip(to.iter()) {
        if *old == lifetime {
            return Some(*new);
        }
    }
    None
}
