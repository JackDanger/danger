// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What name resolution asks before its items are closed.

ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits, HasTraits, IsClosed, sort_at };
ghost { from Rattle.types.specs.Table use Has };
ghost { from Rattle.types.types use closed-Sort as Sort };
ghost { from RattleLemmas.Options use IfSome, IsSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::assumed::is_on_other_type;
use crate::check::any_instance;
use crate::impls::push_entries;
use crate::matching::{Fit, Matched, match_type};
use base::{ItemId, SmallVec};
use types::proved::Inference;
use types::{Head, Item, ItemKind, Items, Part, Sort, Table, Ty};
use walk::Members;

/// Whether some arguments for its parameters could make an item's type equal to `ty`.
pub fn may_match(from: &Table, pattern: Ty, types: &Inference, ty: Ty) -> bool
    requires has { Has types.now.table ty }
    requires own { Has from.now pattern }
{
    match_type(types, from, pattern, ty, &mut Matched::new()) != Fit::No || types.has_error(ty)
}

/// Whether some arguments could make two items' types equal.
pub fn may_overlap(left: &Item, a: Ty, right: &Item, b: Ty) -> bool
    requires { Has left.now.table a × Has right.now.table b }
{
    if !left.has_its_parameters() || !right.has_its_parameters() {
        return true;
    }

    let mut types = Inference::new();
    let first = any_instance(&mut types, left, a);
    let second = any_instance(&mut types, right, b);
    types.unify(first, second)
}

/// It is `None` if the part is malformed.
pub fn is_condition(items: &Items, trait_id: ItemId, index: u32) -> Option<bool>
    requires { sort_at items.now trait_id ≡ Some Sort.Trait }
{
    let table = items.present(trait_id).table();
    match items.present_trait(trait_id).parts().get(index as usize) {
        Some(Part::Witness(bound)) => is_on_other_type(table, *bound),
        _ => Some(false),
    }
}

/// Whether a trait has an associated type, or any that its bounds lead to has.
pub fn has_types(items: &Items, trait_id: ItemId) -> bool
    requires traits { HasTraits items.now ⊎ IsClosed items.now }
    requires is_trait { sort_at items.now trait_id ≡ Some Sort.Trait }
{
    leads_to_types(items, trait_id).unwrap()
}

/// It is `None` if it meets a missing trait.
pub(crate) fn leads_to_types(items: &Items, trait_id: ItemId) -> Option<bool>
    ensures {
        HasTraits items.now ⊎ IsClosed items.now
        → sort_at items.now trait_id ≡ Some Sort.Trait
        → IsSome result
    }
{
    let mut seen = SmallVec::new();
    seen.push(trait_id);
    let (mut next, mut members) = (0usize, Members::new());
    while next < seen.len() {
        let id = seen.as_slice()[next];
        if !items.has(id, Sort::Trait) {
            return None;
        }
        if declares_types(items, id, &mut seen, &mut members) {
            return Some(true);
        }
        next += 1;
    }
    Some(false)
}

/// If not, this adds the traits of its bounds to `seen`.
fn declares_types(
    items: &Items,
    id: ItemId,
    seen: &mut SmallVec<ItemId>,
    members: &mut Members<ItemId>,
) -> bool
    requires { sort_at items.now id ≡ Some Sort.Trait }
    ensures {
        HasTraits items.now ⊎ IsClosed items.now
        → All (λ it. sort_at items.now it ≡ Some Sort.Trait) seen.old
        → All (λ it. sort_at items.now it ≡ Some Sort.Trait) seen.new
    }
{
    let (item, parts) = (items.present(id), items.present_trait(id).parts());
    for index in 1..parts.len() {
        match &parts[index] {
            Part::Witness(_) => {}
            _ => return true,
        }
        if let Some(other) = trait_of_part(item, index)
            && !members.contains(seen.as_slice(), other)
        {
            seen.push(other);
        }
    }
    false
}

fn trait_of_part(item: &Item, index: usize) -> Option<ItemId>
    ensures {
        (items : _)
        → HasItsTraits items item.now
        → IfSome result (λ it. sort_at items it ≡ Some Sort.Trait)
    }
{
    if let ItemKind::Trait(it) = item.kind()
        && let Some(Part::Witness(bound)) = it.parts().get(index)
        && let Head::Bound { trait_id, .. } = item.own_table().head_at(*bound)
    {
        return Some(trait_id);
    }
    None
}

pub(crate) fn entries_of(items: &[Item]) -> Vec<(ItemId, ItemId)> {
    let mut entries = Vec::with_capacity(items.len());
    for item in items {
        push_entries(item, &mut entries);
    }
    entries
}
