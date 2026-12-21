// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An index that is filled once.

ghost { from Rattle.base.specs.FixedIndex use StillFinds, position_in };
ghost { from RattleLemmas.Options use IfSome };
ghost { from native.List use get_elem? as slice_get };

use super::{EMPTY, probe, size_for};
use crate::ItemId;

/// An id's position is that in the order of adding. A slot takes a quarter of an [`super::ItemIndex`]'s
/// bytes, since it has only the position.
#[derive(Drop)]
pub struct FixedIndex {
    ids: Vec<ItemId>,
    slots: Vec<u32>,
}

impl FixedIndex {
    pub fn with_room(count: usize) -> Self
        ensures { length result.ids ≡ 0 }
    {
        FixedIndex {
            ids: Vec::with_capacity(count),
            slots: vec![EMPTY; size_for(count)],
        }
    }

    /// Says whether the id is new. It is `None` if there is no room.
    #[inline(always)]
    pub fn add(&mut self, id: ItemId) -> Option<bool>
        ensures new {
            result ≡ Some true → length self.new.ids ≡ length self.old.ids + 1
        }
        ensures old { result ≢ Some true → self.new ≡ self.old }
        ensures adds { result ≡ Some true → self.new.ids ≡ self.old.ids ++ [ id ] }
        ensures keeps { StillFinds self.old self.new }
        ensures finds {
            result ≡ Some true → position_in self.new id ≡ Some (length self.old.ids)
        }
    {
        let position = u32::try_from(self.ids.len())
            .ok()
            .filter(|it| *it != EMPTY)?;
        let count = self.slots.len();
        for attempt in 0..count {
            let index = probe(count, id, attempt);
            let Some(found) = self.id_at(self.slots[index] as usize) else {
                self.slots[index] = position;
                self.ids.push(id);
                return Some(true);
            };
            if found.to_bits() == id.to_bits() {
                return Some(false);
            }
        }
        None
    }

    #[inline]
    pub fn get(&self, id: ItemId) -> Option<usize>
        ensures position { result ≡ position_in self.now id }
        ensures within { IfSome result (λ it. it < length self.now.ids) }
        ensures own { IfSome result λ it. slice_get self.now.ids it ≡ Some id }
        ensures small { IfSome result (λ it. it < 2 ^ 32) }
    {
        let slots = self.slots.as_slice();
        for attempt in 0..slots.len() {
            let position = slots[probe(slots.len(), id, attempt)] as usize;
            let Some(found) = self.id_at(position) else {
                return None;
            };
            if found.to_bits() == id.to_bits() {
                return Some(position);
            }
        }
        None
    }

    #[inline]
    fn id_at(&self, position: usize) -> Option<ItemId>
        ensures { result ≡ slice_get self.now.ids position }
    {
        self.ids.as_slice().get(position).copied()
    }
}
