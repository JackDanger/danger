// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Remembering the items that were looked up last, which are likely to be wanted again.

ghost { from Rattle.types.specs.Internal.Recent use AreFound, IsFound, IsRecent };
ghost { from Rattle.types.specs.Layout.Lookup use Items, at_position, item_at, position_of };
ghost { from RattleLemmas.Options use IfSome, IsSome };
ghost { from std.Option use map as option_map };

use crate::{Item, Items};
use base::ItemId;

const SLOT_COUNT: usize = 256;

/// What [`Items::find_listed`] gave for an id.
#[derive(Clone, Copy)]
pub(super) struct Found<'a> {
    id: ItemId,
    pub(super) position: usize,
    pub(super) item: &'a Item,
}

/// Ids share the slots, and each slot keeps the last that was looked up.
#[derive(Drop)]
pub(super) struct Recent<'a> {
    slots: Vec<Option<Found<'a>>>,
}

impl<'a> Recent<'a> {
    pub(super) fn new() -> Self
        ensures { (items : Items) → IsRecent items result }
    {
        Recent {
            slots: vec![None; SLOT_COUNT],
        }
    }

    #[inline]
    pub(super) fn slots(&self) -> &[Option<Found<'a>>]
        ensures { result.now ≡ self.now.slots }
    {
        self.slots.as_slice()
    }

    /// The same as `items.find_listed(id)`.
    #[inline]
    pub(super) fn find_listed(&mut self, items: &'a Items, id: ItemId) -> Option<(usize, &'a Item)>
        requires { IsRecent items.now self.old }
        ensures recent { IsRecent items.now self.new }
        ensures found { option_map (λ it. it.1.now) result ≡ item_at items.now id }
        ensures listed {
            IfSome result
              λ it. (position_of items.now id ≡ Some it.0) × IsSome (at_position items.now it.0)
        }
    {
        match recall(self.slots(), id) {
            Some(found) => Some((found.position, found.item)),
            None => self.look_up(items, id),
        }
    }

    fn look_up(&mut self, items: &'a Items, id: ItemId) -> Option<(usize, &'a Item)>
        requires { IsRecent items.now self.old }
        ensures recent { IsRecent items.now self.new }
        ensures found { option_map (λ it. it.1.now) result ≡ item_at items.now id }
        ensures listed {
            IfSome result
              λ it. (position_of items.now id ≡ Some it.0) × IsSome (at_position items.now it.0)
        }
    {
        let (position, item) = items.find_listed(id)?;
        self.slots[slot_of(id)] = Some(Found { id, position, item });
        Some((position, item))
    }
}

/// There may be no slots at all.
#[inline]
pub(super) fn recall<'a>(slots: &[Option<Found<'a>>], id: ItemId) -> Option<Found<'a>>
    ensures {
        (items : Items)
        → AreFound items slots.now
        → IfSome result λ it. (it.id ≡ id) × IsFound items it
    }
{
    match slots.get(slot_of(id)) {
        Some(&Some(found)) if found.id == id => Some(found),
        _ => None,
    }
}

#[inline]
fn slot_of(id: ItemId) -> usize
    ensures { result < 256 }
{
    // The low bits of an id depend on too little of its path.
    (id.to_bits() / 0x1_0000_0000 % SLOT_COUNT as u64) as usize
}
