// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding impls and their members.

use crate::terms::trait_of;
use base::{ItemId, KeyFilter};
use parallel::Shards;
use pool::Pool;
use std::collections::HashMap;
use std::hash::Hash;
use types::{Head, IdLists, Item, ItemKind, Listings, Owner, SharedLists};

/// Every impl for a bare parameter is filed under this head.
pub(crate) const ANY_TYPE: Head = Head::Parameter(0);

/// And every impl for `str` or for a slice is under this one, which no type has.
pub(crate) const UNSIZED: Head = Head::DynTable;

/// It lists the impls of a trait for a head, a head's own impls, and the traits that have a method.
#[derive(Drop)]
pub(crate) struct Index {
    lists: Shards<IdLists>,
    asked: KeyFilter,
}

/// A list's key, and an id for it.
pub(crate) type Listing = (ItemId, ItemId);

impl Index {
    pub(crate) fn new(shards: usize) -> Self {
        Index {
            lists: Shards::new(shards),
            asked: KeyFilter::none(),
        }
    }

    pub(crate) fn above(below: &SharedLists, shards: usize) -> Self {
        Index {
            lists: below.shards(shards),
            asked: KeyFilter::none(),
        }
    }

    pub(crate) fn record_in(&mut self, asked: &KeyFilter) {
        self.asked = asked.clone();
    }

    /// What has been asked of it, and of the trait solver's index.
    pub(crate) fn asked(&self) -> &KeyFilter {
        &self.asked
    }

    pub(crate) fn reserve(&mut self, additional: usize) {
        self.lists.reserve(additional);
    }

    pub(crate) fn add(&mut self, item: &Item) {
        if let Some((key, id)) = listing_of(item) {
            self.lists.of_mut(key).insert(key, id);
        }
    }

    pub(crate) fn add_library(&mut self, lists: &Listings) {
        lists.add_to(&mut self.lists);
    }

    pub(crate) fn add_all(&mut self, pool: &Pool, listings: &[&[Listing]]) {
        self.lists.extend(pool, 0, listings);
    }

    pub(crate) fn remove(&mut self, item: &Item) {
        if let Some((key, id)) = listing_of(item) {
            self.lists.of_mut(key).remove(key, id);
        }
    }

    /// The impls of the trait, or the inherent ones, and anything else whose key collides.
    pub(crate) fn candidates(&self, trait_id: Option<ItemId>, head: Head) -> &[ItemId] {
        self.get(key_of(trait_id, head))
    }

    /// `method` is the hash of its name.
    pub(crate) fn traits_with(&self, method: ItemId) -> &[ItemId] {
        self.get(method)
    }

    /// The dependencies' inherent impls, by [`member_key`].
    pub(crate) fn imported_with(&self, key: ItemId) -> &[ItemId] {
        self.get(key)
    }

    fn get(&self, key: ItemId) -> &[ItemId] {
        self.asked.note(key);
        self.lists.of(key).get(key)
    }
}

/// If it is a default or inherent impl, its trait and the head that it is filed under.
pub(crate) fn filing_of(item: &Item) -> Option<(Option<ItemId>, Head)> {
    let ItemKind::Impl(it) = item.kind() else {
        return None;
    };
    if item.is_named_impl() {
        return None;
    }
    if it.unsized_trait().is_some() && !item.is_impl_for_dyn() {
        return Some((it.unsized_trait(), UNSIZED));
    }

    let table = item.own_table();
    let head = match table.head_at(it.self_ty()) {
        Head::Parameter(_) => ANY_TYPE,
        other => other,
    };
    let trait_id = it
        .implements()
        .and_then(|bound| trait_of(table.head_at(bound)));
    Some((trait_id, head))
}

pub(crate) fn listing_of(item: &Item) -> Option<Listing> {
    match item.kind() {
        ItemKind::Impl(_) => {
            let (trait_id, head) = filing_of(item)?;
            Some((key_of(trait_id, head), item.id()))
        }
        ItemKind::Function(signature) => {
            let trait_id = signature.owner().enclosing_trait()?;
            Some((ItemId::root(item.name()), trait_id))
        }
        _ => match item.constant()? {
            (Owner::Trait(trait_id, _), _) => Some((ItemId::root(item.name()), trait_id)),
            _ => None,
        },
    }
}

/// If it is an inherent impl, its head and its members. It is also listed under each [`member_key`].
pub(crate) fn inherent_members(item: &Item) -> Option<(Head, &[ItemId])> {
    match (filing_of(item)?, item.kind()) {
        ((None, head), ItemKind::Impl(it)) => Some((head, it.members())),
        _ => None,
    }
}

pub(crate) fn member_key(head: Head, name: &str) -> ItemId {
    key_of(None, head).child(name)
}

/// An interface's file has these, so they can't depend on how the compiler was built, as a derived hash does.
fn key_of(trait_id: Option<ItemId>, head: Head) -> ItemId {
    let spread = (head.fingerprint() as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    ItemId::from_bits(trait_id.map_or(0, |id| id.to_bits()) ^ spread)
}

/// A list that is usually one id.
#[derive(Drop)]
pub(crate) enum Ids {
    One([ItemId; 1]),
    Many(Vec<ItemId>),
}

pub(crate) fn push<K: Copy + Eq + Hash>(lists: &mut HashMap<K, Ids>, key: K, id: ItemId) {
    let mut all = match lists.insert(key, Ids::One([id])) {
        None => return,
        Some(Ids::One(first)) => first.to_vec(),
        Some(Ids::Many(earlier)) => earlier,
    };
    all.push(id);
    lists.insert(key, Ids::Many(all));
}

pub(crate) fn or_empty(list: Option<&Ids>) -> &[ItemId] {
    match list {
        Some(Ids::One(only)) => only,
        Some(Ids::Many(all)) => all,
        None => &[],
    }
}
