// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lists of items, by a key that is a hash.

pub mod listings;

ghost { from Rattle.base.specs.ItemIndex use positions };
ghost { from RattleLemmas.Options use ForSome };

use base::{ItemId, ItemIndex};
use listings::SharedLists;
use parallel::{Numbered, Shard, Table};

/// Each list is sorted and has no repeats, so it doesn't depend on the order in which it was filled.
#[derive(Drop)]
pub struct IdLists {
    own: Layer,
    /// A list here counts until `own` has its key, which starts from a copy of it.
    below: Option<SharedLists>,
}

#[derive(Drop)]
struct Layer {
    by_key: ItemIndex,
    lists: Vec<List>,
    ghost in_range: {
        (key : ℕ) → ForSome (positions by_key key) (λ position. position < length lists)
    },
}

#[derive(Drop)]
struct List {
    only: [ItemId; 1],
    /// It replaces `only` once the list has changed.
    longer: Option<Vec<ItemId>>,
}

impl List {
    #[inline]
    fn ids(&self) -> &[ItemId] {
        match &self.longer {
            Some(ids) => ids.as_slice(),
            None => &self.only,
        }
    }

    fn insert(&mut self, id: ItemId) {
        let ids = self.lengthen();
        if let Err(index) = ids.binary_search(&id) {
            ids.insert(index, id);
        }
    }

    fn push(&mut self, id: ItemId) {
        self.lengthen().push(id);
    }

    fn remove(&mut self, id: ItemId) {
        self.lengthen().retain(|other| *other != id);
    }

    #[inline(always)]
    fn lengthen(&mut self) -> &mut Vec<ItemId> {
        let only = self.only;
        self.longer.get_or_insert_with(|| only.to_vec())
    }
}

impl Layer {
    fn new() -> Self {
        Layer {
            by_key: ItemIndex::new(),
            lists: Vec::new(),
        }
    }

    fn reserve(&mut self, additional: usize) {
        self.by_key.reserve(additional);
        self.lists.reserve(additional);
    }

    #[inline]
    fn get(&self, key: ItemId) -> Option<&[ItemId]> {
        Some(self.lists[self.by_key.get(key)?].ids())
    }

    fn insert(&mut self, key: ItemId, id: ItemId) {
        match self.by_key.get(key) {
            Some(position) => self.lists[position].insert(id),
            None => self.add(
                key,
                List {
                    only: [id],
                    longer: None,
                },
            ),
        }
    }

    fn push(&mut self, key: ItemId, id: ItemId) {
        match self.by_key.get(key) {
            Some(position) => self.lists[position].push(id),
            None => self.insert(key, id),
        }
    }

    fn remove(&mut self, key: ItemId, id: ItemId) {
        if let Some(position) = self.by_key.get(key) {
            self.lists[position].remove(id);
        }
    }

    fn add(&mut self, key: ItemId, list: List) {
        self.by_key.insert(key, self.lists.len());
        self.lists.push(list);
    }
}

impl IdLists {
    pub fn new() -> Self {
        IdLists {
            own: Layer::new(),
            below: None,
        }
    }

    fn above(below: &SharedLists) -> Self {
        IdLists {
            own: Layer::new(),
            below: Some(below.clone()),
        }
    }

    pub fn reserve(&mut self, additional: usize) {
        self.own.reserve(additional);
    }

    pub fn get(&self, key: ItemId) -> &[ItemId] {
        if let Some(ids) = self.own.get(key) {
            return ids;
        }
        match &self.below {
            Some(below) => below.get(key).unwrap_or(&[]),
            None => &[],
        }
    }

    pub fn insert(&mut self, key: ItemId, id: ItemId) {
        self.take_over(key);
        self.own.insert(key, id);
    }

    /// Takes constant time, but leaves the list unsorted. So never mix it with [`Self::insert`].
    pub fn push(&mut self, key: ItemId, id: ItemId) {
        self.take_over(key);
        self.own.push(key, id);
    }

    pub fn remove(&mut self, key: ItemId, id: ItemId) {
        self.take_over(key);
        self.own.remove(key, id);
    }

    /// Copies a shared list that is about to change.
    #[inline]
    fn take_over(&mut self, key: ItemId) {
        if let Some(below) = &self.below
            && let Some(ids) = below.get(key)
            && self.own.get(key).is_none()
        {
            self.own.add(
                key,
                List {
                    only: [key],
                    longer: Some(ids.to_vec()),
                },
            );
        }
    }
}

impl Table for IdLists {
    fn empty() -> Self {
        IdLists::new()
    }

    fn make_room(&mut self, additional: usize) {
        self.reserve(additional);
    }
}

impl Shard<ItemId> for IdLists {
    fn add_all(&mut self, entries: &[Numbered<ItemId>]) -> bool {
        for it in entries {
            self.insert(it.key, it.entry);
        }
        true
    }
}
