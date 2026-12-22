// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding a member by its name among a type's inherent impls. A dependency's index has the same lists
//! for its own impls.

ghost { from Rattle.resolve.specs.Terms use HasItem, IsOneOf };
ghost { from RattleLemmas.Options use IfSome, OnSome };

use crate::Definitions;
use crate::definitions::index::{Index, inherent_members, member_key};
use base::ItemId;
use std::collections::HashSet;
use types::{Head, IdLists, Item, ItemKind, Items, Owner};

#[derive(Drop)]
pub(crate) struct Crowded {
    /// By [`member_key`]. An id is a hash, so an impl here may lack the member.
    by_name: IdLists,
    is_complete: bool,
}

impl Crowded {
    pub(crate) fn new() -> Self {
        Crowded {
            by_name: IdLists::new(),
            is_complete: false,
        }
    }

    /// Each list is in the order of its head's impls.
    pub(crate) fn of(items: &Items, index: &Index) -> Self {
        let (mut left, mut heads) = (HashSet::new(), Vec::new());
        for item in items.added() {
            if let Some((head, _)) = inherent_members(item) {
                left.insert(item.id());
                heads.push((item.id(), head));
            }
        }

        let mut by_name = IdLists::new();
        for (first, head) in heads {
            if !left.contains(&first) {
                continue;
            }
            for &id in index.candidates(None, head) {
                if left.remove(&id) {
                    list_members(&mut by_name, items, id);
                }
            }
        }
        Crowded {
            by_name,
            is_complete: true,
        }
    }

    /// It is `None` if the caller has to try each impl.
    pub(crate) fn impls_with(&self, key: ItemId) -> Option<&[ItemId]> {
        self.is_complete.then_some(self.by_name.get(key))
    }

    pub(crate) fn is_complete(&self) -> bool {
        self.is_complete
    }

    /// Starts over if a new item could make an answer incomplete.
    pub(crate) fn note(&mut self, item: &Item) {
        if self.is_complete && may_miss(item) {
            *self = Crowded::new();
        }
    }
}

impl Definitions {
    pub(crate) fn member(&self, owner: ItemId, name: &str) -> Option<&Item>
        ensures has { IfSome result (λ it. IsOneOf self.now.items it.now) }
        ensures owner { OnSome result (HasItem self.now.items owner) }
    {
        Some(self.member_and_owner(owner, name)?.0)
    }

    /// An id is a hash, so this also compares the path. Only the library names a method that it supplies.
    pub(crate) fn member_and_owner(&self, owner: ItemId, name: &str) -> Option<(&Item, &Item)>
        ensures has { IfSome result (λ it. IsOneOf self.now.items it.0.now) }
        ensures owner { OnSome result (HasItem self.now.items owner) }
    {
        let found = self.items.find_known(owner.child(name))?;
        let parent = found
            .path()
            .as_str()
            .strip_suffix(name)?
            .strip_suffix("::")?;
        let outer = self.items.find_known(owner)?;
        let is_hidden = outer.lang().is_some()
            && self.items.is_supplied(found.id())
            && !self.is_library();
        if parent == outer.path().as_str() && !is_hidden {
            Some((found, outer))
        } else {
            None
        }
    }

    /// The inherent impls for a head that may have this member, and anything whose key collides.
    pub(crate) fn candidates_with(&self, head: Head, name: &str) -> &[ItemId] {
        match self.by_name(head, name) {
            Some(listed) => listed,
            None => self.index.candidates(None, head),
        }
    }

    #[inline]
    pub(crate) fn by_name(&self, head: Head, name: &str) -> Option<&[ItemId]> {
        let key = member_key(head, name);
        let (own, others) = (self.crowded.impls_with(key)?, self.index.imported_with(key));
        if own.is_empty() {
            Some(others)
        } else {
            others.is_empty().then_some(own)
        }
    }
}

fn list_members(by_name: &mut IdLists, items: &Items, id: ItemId) {
    let Some((head, members)) = items.find(id).and_then(|it| inherent_members(it)) else {
        return;
    };
    for &member in members {
        if let Some(found) = items.find(member) {
            by_name.insert(member_key(head, found.name()), id);
        }
    }
}

fn may_miss(item: &Item) -> bool {
    match item.kind() {
        ItemKind::Impl(it) => it.implements().is_none(),
        _ => impl_around(item).is_some(),
    }
}

pub fn impl_around(item: &Item) -> Option<ItemId> {
    let owner = match item.kind() {
        ItemKind::Function(it) => it.owner(),
        _ => item.constant()?.0,
    };
    match owner {
        Owner::Impl(id) => Some(id),
        _ => None,
    }
}

/// What a search by name reads. It changes with any impl's member of this name.
pub(crate) fn members_key(name: &str) -> ItemId {
    ItemId::root("{members}").child(name)
}
