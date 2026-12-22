// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the crate's returned `impl Trait`s stand for, which comes from bodies and so isn't in the definitions.

use crate::Changes;
use base::ItemId;
use std::collections::HashMap;
use types::{Head, IdLists, Item};

/// The aliases, and the items of the closures in them.
#[derive(Drop)]
pub struct MadeItems {
    items: HashMap<ItemId, Item>,
    /// By their types.
    impls: IdLists,
}

impl MadeItems {
    pub fn new() -> Self {
        MadeItems {
            items: HashMap::new(),
            impls: IdLists::new(),
        }
    }

    pub fn insert(&mut self, item: Item) {
        if let Some(Head::Named(ty)) = item.self_head() {
            self.impls.push(ty, item.id());
        }
        self.items.insert(item.id(), item);
    }

    /// Adds each id that the two differ at.
    pub fn add_changes(&self, old: &MadeItems, changes: &mut Changes) {
        self.add_unlike(old, changes);
        old.add_unlike(self, changes);
    }

    pub(super) fn find(&self, id: ItemId) -> Option<&Item> {
        self.items.get(&id)
    }

    pub(super) fn impls_of(&self, ty: ItemId) -> &[ItemId] {
        self.impls.get(ty)
    }

    fn add_unlike(&self, other: &MadeItems, changes: &mut Changes) {
        for (id, item) in self.items.iter() {
            if !matches!(other.find(*id), Some(it) if it.is_same(item)) {
                changes.add(*id);
            }
        }
    }
}
