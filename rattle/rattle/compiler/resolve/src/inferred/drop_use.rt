// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.resolve.specs.Arities use HasArities, HasSlot, IsFlawless, slot_count };
ghost { from Rattle.resolve.specs.Rounds use IsOf };
ghost { from Rattle.resolve.specs.Terms use HasData, HasFirsts };
ghost { from Rattle.types.specs.Closure.Closed use KnowsHead };
ghost { from Rattle.types.specs.Table use Has };
ghost { from Rattle.types.types use head-Head as Head };

use super::arity::{data_item, definition_in, open, parameter_at};
use super::fields_of;
use crate::inferred::Known;
use base::ItemId;
use types::{DropUse, Head, Item, Items, LangItem, Lifetime, Ty};
use walk::Preorder;

/// Adds what the fields' drops use to what each written `Drop` uses.
pub(super) fn uses_of(
    items: &Items,
    known: &Known<'_>,
    item: &Item,
    before: &[DropUse],
) -> Vec<DropUse>
    requires known { IsOf items.now known.now }
    requires item { IsFlawless items.now item.now }
    requires slots { length before.now ≡ slot_count item.now }
    ensures { length result ≡ length before.now }
{
    if item.lang() == Some(LangItem::PhantomData) {
        return vec![DropUse::Drops; before.len()];
    }
    if before.is_empty() || is_unique_slice(item) || item.lang() == Some(LangItem::ManuallyDrop) {
        return vec![DropUse::Ignores; before.len()];
    }

    let mut uses = before.to_vec();
    let mut walk = Preorder::empty();
    walk.enter_with(&fields_of(item), DropUse::Drops);
    while let Some((ty, how)) = walk.next() {
        visit_parameter(items, item, ty, how, &mut walk, &mut uses);
        visit_lifetimes(items, known, item, ty, how, &mut uses);
        enter(items, known, item, ty, how, &mut walk);
    }
    uses
}

fn visit_parameter(
    items: &Items,
    item: &Item,
    ty: Ty,
    how: DropUse,
    walk: &mut Preorder<(Ty, DropUse)>,
    uses: &mut Vec<DropUse>,
)
    requires item { HasArities items.now item.now }
    requires has { Has item.now.table ty }
    requires walk { HasFirsts item.now.table walk.old }
    requires slots { length uses.old ≡ slot_count item.now }
    ensures walk { HasFirsts item.now.table walk.new }
    ensures slots { length uses.new ≡ length uses.old }
{
    let Some((slot, bound)) = parameter_at(items, item, ty) else {
        return;
    };
    record(uses, slot, how);
    if let Some(bound) = bound {
        walk.push((bound, how));
    }
}

fn visit_lifetimes(
    items: &Items,
    known: &Known<'_>,
    item: &Item,
    ty: Ty,
    how: DropUse,
    uses: &mut Vec<DropUse>,
)
    requires known { IsOf items.now known.now }
    requires item { IsFlawless items.now item.now }
    requires has { Has item.now.table ty }
    requires slots { length uses.old ≡ slot_count item.now }
    ensures { length uses.new ≡ length uses.old }
{
    let (head, lifetimes, _parts) = open(item, ty);
    for slot in 0..lifetimes.len() {
        if let Lifetime::Declared(index) = lifetimes[slot] {
            record(uses, index as usize, use_in(items, known, head, slot, how));
        }
    }
}

/// Adds the types in `ty` to the walk.
fn enter(
    items: &Items,
    known: &Known<'_>,
    item: &Item,
    ty: Ty,
    how: DropUse,
    walk: &mut Preorder<(Ty, DropUse)>,
)
    requires known { IsOf items.now known.now }
    requires item { IsFlawless items.now item.now }
    requires has { Has item.now.table ty }
    requires walk { HasFirsts item.now.table walk.old }
    ensures { HasFirsts item.now.table walk.new }
{
    let (head, lifetimes, parts) = open(item, ty);
    for index in 0..parts.len() {
        walk.push((
            parts[index],
            use_in(items, known, head, lifetimes.len() + index, how),
        ));
    }
}

pub(super) fn use_so_far(items: &Items, known: &Known<'_>, id: ItemId, slot: usize) -> DropUse
    requires known { IsOf items.now known.now }
    requires is_type { HasData items.now id }
    requires slot { HasSlot items.now id slot }
{
    let named = data_item(items, id);
    match known.get(id) {
        Some(facts) => facts.drop_uses[slot],
        None => definition_in(named).drop_uses()[slot],
    }
}

fn use_in(items: &Items, known: &Known<'_>, head: Head, slot: usize, outer: DropUse) -> DropUse
    requires known { IsOf items.now known.now }
    requires head { KnowsHead items.now head }
    requires slot { (id : ℕ) → head ≡ Head.Named id → HasSlot items.now id slot }
{
    match head {
        _ if outer != DropUse::Drops => outer,
        Head::Named(id) if is_unique_slice(items.present(id)) => DropUse::Ignores,
        Head::Named(id) => use_so_far(items, known, id, slot),
        Head::Array | Head::Tuple => DropUse::Drops,
        Head::Part(_) | Head::Bound { .. } => DropUse::Uses,
        _ => DropUse::Ignores,
    }
}

/// It has a written drop, but like a `&mut T`'s that does nothing.
fn is_unique_slice(item: &Item) -> bool {
    item.lang() == Some(LangItem::MutSlice)
}

fn record(uses: &mut Vec<DropUse>, slot: usize, how: DropUse)
    requires { slot < length uses.old }
    ensures { length uses.new ≡ length uses.old }
{
    let most = how.max(uses[slot]);
    uses[slot] = most;
}
