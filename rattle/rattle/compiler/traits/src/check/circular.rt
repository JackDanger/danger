// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refuses impls whose supertraits rest on each other.
//!
//! With `A: Sync` and `B: A`, `impl<T: B> A for T` takes `Sync` from the `A` in its `B`. That is fine
//! until `impl B for S` takes its `A` from that very impl, which would make any `S` `Sync`.

ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.types.specs.Table use Has };

use crate::bounds::trait_in;
use crate::proved::Solver;
use base::{ItemId, SmallVec};
use types::proved::Inference;
use types::{Head, Item, ItemKind, Items, Part, Sort, Table, Ty};
use walk::Seen;

/// A real chain takes a few steps for each impl on it.
const MAX_STEPS: u32 = 1 << 16;

/// Whether `ty` has each marker that a bound by this trait implies, by a search of its own. If every
/// impl shows that, then so does any bound that holds, by induction on the impls that show it.
pub(crate) fn has_implied_markers(
    solver: &Solver<'_>,
    inference: &mut Inference,
    trait_id: ItemId,
    ty: Ty,
) -> bool
    requires ready { IsReady solver.now inference.old }
    requires has { Has inference.old.table ty }
    ensures { Continues solver.now inference.old inference.new }
{
    let implied = implied_by(solver.items(), trait_id);
    for &id in implied.as_slice() {
        if id != trait_id && lacks_marker(solver, inference, id, ty) {
            return false;
        }
    }
    true
}

fn lacks_marker(solver: &Solver<'_>, inference: &mut Inference, id: ItemId, ty: Ty) -> bool
    requires ready { IsReady solver.now inference.old }
    requires has { Has inference.old.table ty }
    ensures { Continues solver.now inference.old inference.new }
{
    if !solver.items().has(id, Sort::Trait) || !solver.items().known_trait(id).is_marker() {
        return false;
    }
    solver.witness(inference, id, ty).is_none()
}

/// The trait, and each of its supertraits once.
fn implied_by(items: &Items, trait_id: ItemId) -> SmallVec<ItemId> {
    let (mut all, mut next) = (SmallVec::from_slice(&[trait_id]), 0usize);
    while next < all.len() {
        add_supertraits(items, all.as_slice()[next], &mut all);
        next = next.saturating_add(1);
    }
    all
}

fn add_supertraits(items: &Items, trait_id: ItemId, all: &mut SmallVec<ItemId>) {
    for index in 0..part_count(items, trait_id) {
        if let Some((Head::Parameter(0), id)) = part_bound(items, trait_id, index)
            && !all.as_slice().contains(&id)
        {
            all.push(id);
        }
    }
}

fn part_count(items: &Items, trait_id: ItemId) -> usize {
    let Some(item) = items.find(trait_id) else {
        return 0;
    };
    match item.kind() {
        ItemKind::Trait(it) => it.parts().len(),
        _ => 0,
    }
}

/// If a trait's part is a witness, the head of its subject and its trait.
pub(crate) fn part_bound(items: &Items, trait_id: ItemId, index: usize) -> Option<(Head, ItemId)> {
    let item = items.find(trait_id)?;
    let ItemKind::Trait(it) = item.kind() else {
        return None;
    };
    let Part::Witness(bound) = it.parts().get(index)? else {
        return None;
    };
    let subject = child_in(item.table(), *bound, 0)?;
    Some((
        own_head(item, subject)?,
        trait_in(head_in(item.table(), *bound)?)?,
    ))
}

/// `Error` stands for a part of any witness but the trait's own, which is its last parameter.
fn own_head(item: &Item, subject: Ty) -> Option<Head> {
    let head = head_in(item.table(), subject)?;
    if !matches!(head, Head::Part(_)) {
        return Some(head);
    }
    let own = Head::Parameter(item.generics().parameter_count().saturating_sub(1));
    let whole = head_in(item.table(), child_in(item.table(), subject, 0)?)?;
    Some(if whole == own { head } else { Head::Error })
}

/// A term that an impl stores. `caller` is the place of the term that gave that impl its arguments.
#[derive(Clone, Copy)]
struct Stored {
    owner: ItemId,
    term: Ty,
    caller: Option<usize>,
}

/// Whether following supertraits from one of an impl's stored witnesses never ends.
pub(crate) fn has_endless_part(items: &Items, item: &Item, index: u32) -> bool {
    let Some(start) = stored(items, item.id(), index, None) else {
        return false;
    };
    let (mut pending, mut callers, mut seen) = (
        SmallVec::from_slice(&[start]),
        SmallVec::new(),
        Seen::new(),
    );
    while let Some(next) = pending.pop() {
        if callers.len() > MAX_STEPS as usize {
            return true;
        }
        if !follow(items, next, &mut pending, &mut callers, &mut seen) {
            return true;
        }
    }
    false
}

/// Finds the impl that a witness is, and adds its supertraits' witnesses. It is false if that never ends.
fn follow(
    items: &Items,
    start: Stored,
    pending: &mut SmallVec<Stored>,
    callers: &mut SmallVec<Stored>,
    seen: &mut Seen<(ItemId, Ty)>,
) -> bool {
    let (mut at, mut wanted) = (start, SmallVec::new());
    for _ in 0..MAX_STEPS {
        let Some(next) = step(items, at, &mut wanted, callers) else {
            add_parts(items, at, pending, callers, seen);
            return true;
        };
        at = next;
    }
    false
}

fn add_parts(
    items: &Items,
    at: Stored,
    pending: &mut SmallVec<Stored>,
    callers: &mut SmallVec<Stored>,
    seen: &mut Seen<(ItemId, Ty)>,
) -> Option<()> {
    let Head::Impl(id) = head_in(items.find(at.owner)?.table(), at.term)? else {
        return None;
    };
    let trait_id = trait_of(items.find(id)?)?;
    if is_repeated(items, trait_id, at, seen) {
        return None;
    }

    let caller = callers.len();
    callers.push(at);
    for part in 0..part_count(items, trait_id) {
        add_part(items, (id, trait_id), part, caller, pending);
    }
    Some(())
}

/// `Self` is the same throughout. But under a trait's other arguments one term is many witnesses.
fn is_repeated(items: &Items, trait_id: ItemId, at: Stored, seen: &mut Seen<(ItemId, Ty)>) -> bool {
    // Each trait has `Self` and its own witness.
    if !matches!(items.find(trait_id), Some(item) if item.generics().parameter_count() == 2) {
        return false;
    }
    !seen.is_new((at.owner, at.term))
}

fn add_part(
    items: &Items,
    (id, trait_id): (ItemId, ItemId),
    part: usize,
    caller: usize,
    pending: &mut SmallVec<Stored>,
) -> Option<()> {
    if part_bound(items, trait_id, part)?.0 != Head::Parameter(0) {
        return None;
    }
    pending.push(stored(items, id, base::checked::to_u32(part), Some(caller))?);
    Some(())
}

pub(crate) fn trait_of(item: &Item) -> Option<ItemId> {
    match item.kind() {
        ItemKind::Impl(it) => trait_in(head_in(item.table(), it.implements()?)?),
        _ => None,
    }
}

/// `wanted` has the parts that are still to be taken, the next one last. It ends with `None`.
fn step(
    items: &Items,
    at: Stored,
    wanted: &mut SmallVec<u32>,
    callers: &mut SmallVec<Stored>,
) -> Option<Stored> {
    match head_in(items.find(at.owner)?.table(), at.term)? {
        Head::Part(index) => {
            wanted.push(index);
            child_of(items, at, 0)
        }
        Head::Parameter(index) => child_of(
            items,
            *callers.as_slice().get(at.caller?)?,
            index as usize,
        ),
        Head::Impl(id) => {
            let (part, caller) = (wanted.pop()?, callers.len());
            callers.push(at);
            stored(items, id, part, Some(caller))
        }
        _ => None,
    }
}

fn child_of(items: &Items, whole: Stored, index: usize) -> Option<Stored> {
    let term = child_in(items.find(whole.owner)?.table(), whole.term, index)?;
    Some(Stored { term, ..whole })
}

fn stored(items: &Items, owner: ItemId, part: u32, caller: Option<usize>) -> Option<Stored> {
    let ItemKind::Impl(it) = items.find(owner)?.kind() else {
        return None;
    };
    for &(index, term) in it.witnesses() {
        if index == part {
            return Some(Stored {
                owner,
                term,
                caller,
            });
        }
    }
    None
}

fn child_in(table: &Table, whole: Ty, index: usize) -> Option<Ty> {
    if table.has(whole) {
        table.children_at(whole).get(index).copied()
    } else {
        None
    }
}

fn head_in(table: &Table, ty: Ty) -> Option<Head> {
    if table.has(ty) {
        Some(table.head_at(ty))
    } else {
        None
    }
}
