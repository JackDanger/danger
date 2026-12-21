// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The smallest changes. Any other, but `find_mut`, leaves every item to be checked again.

ghost { from Rattle.types.specs.Layout.Lookup use position_of };
ghost { from native.List use set as slice_set };

use super::found::World;
use super::settled::none_if;
use super::{Items, item_in};
use crate::Item;
use base::ItemId;

impl Items {
    #[inline]
    pub(super) fn set_position(&mut self, id: ItemId, position: Option<usize>)
        ensures rest {
            self.new ≡ record self.old {
              last_shard = self.new.last_shard;
              other_shards = self.new.other_shards;
              is_checked = self.new.is_checked;
            }
        }
        ensures position { position_of self.new id ≡ position }
        ensures others {
            (key : ℕ) → key ≢ id → position_of self.new key ≡ position_of self.old key
        }
    {
        let old = self.search(id).cloned();
        self.settled = none_if(self.is_shared(id), self.settled);
        self.changes.note(position, old.as_ref());
        self.by_id.set(id, position);
        let world = World::of(&self.libraries, &self.shared, &self.added, &self.by_id);
        self.found.forget(id, &world);
    }

    pub(super) fn push(&mut self, item: Item)
        ensures {
            self.new ≡ record self.old {
              added = self.old.added ++ [ item ];
              is_checked = self.new.is_checked;
            }
        }
    {
        self.changes
            .note(Some(self.shared.len() + self.added.len()), None);
        let id = item.id();
        self.added.push(item);
        let world = World::of(&self.libraries, &self.shared, &self.added, &self.by_id);
        self.found.forget(id, &world);
    }

    pub(super) fn pop(&mut self) -> Option<Item> {
        let index = self.added.len().checked_sub(1)?;
        self.changes.note(
            Some(self.shared.len() + index),
            item_in(self.added.as_slice(), index),
        );
        let id = self.added[index].id();
        let last = self.added.pop();
        let world = World::of(&self.libraries, &self.shared, &self.added, &self.by_id);
        self.found.forget(id, &world);
        last
    }

    pub(super) fn replace(&mut self, index: usize, item: Item) -> Item
        requires { index < length self.old.added }
        ensures {
            self.new ≡ record self.old {
              added = slice_set self.old.added index item;
              is_checked = self.new.is_checked;
            }
        }
    {
        self.changes.note(
            Some(self.shared.len() + index),
            item_in(self.added.as_slice(), index),
        );
        let id = item.id();
        let old = std::mem::replace(&mut self.added[index], item);
        let world = World::of(&self.libraries, &self.shared, &self.added, &self.by_id);
        self.found.forget(id, &world);
        self.found.forget(old.id(), &world);
        old
    }
}
