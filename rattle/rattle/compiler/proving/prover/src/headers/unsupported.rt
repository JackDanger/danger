// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The items that have no statement because proofs don't support them, or something that they need.
//!
//! This is trusted. These have no description either, so no item that is described may name one.

use crate::Contracts;
use base::ItemId;
use statements::{Error, Located, Stated};
use std::collections::BTreeMap;
use types::{
    Head, ImplRef, ItemKind, ItemRef, Items, KindRef, LangItem, Owner, PartRef, Table, Ty,
};

#[derive(Drop)]
pub struct Unsupported {
    /// Each has the item that it is left out for, which may be itself.
    causes: BTreeMap<ItemId, ItemId>,
}

/// For each item, those that can't be stated without it.
type Users = BTreeMap<ItemId, Vec<ItemId>>;

impl Unsupported {
    /// Starts with the other crates' unsupported types, traits and impls.
    #[never_panics]
    pub fn below(items: &Items, krate: &str, below: &[Contracts]) -> Self {
        let mut causes = BTreeMap::new();
        for contracts in below {
            for id in contracts.unstated() {
                if contracts.krate() != krate
                    && let Some(item) = items.find(*id)
                    && matches!(
                        item.kind(),
                        ItemKind::Type(_) | ItemKind::Trait(_) | ItemKind::Impl(_)
                    )
                    && item.defines().is_none()
                    && !items.is_derived_twin(*id)
                {
                    causes.insert(*id, *id);
                }
            }
        }
        Unsupported { causes }
    }

    #[never_panics]
    pub fn has(&self, id: ItemId) -> bool {
        self.causes.contains_key(&id)
    }

    #[never_panics]
    pub fn cause_of(&self, id: ItemId) -> Option<ItemId> {
        self.causes.get(&id).copied()
    }

    /// The cause of the first of these that a table names.
    #[never_panics]
    pub fn cause_in(&self, table: &Table) -> Option<ItemId> {
        for id in named_in(table) {
            if let Some(cause) = self.cause_of(id) {
                return Some(cause);
            }
        }
        None
    }

    #[never_panics]
    pub fn ids(&self) -> Vec<ItemId> {
        self.causes.keys().copied().collect()
    }

    /// Adds the crate's own, given a try at stating them all. Says whether that try has to be dropped, which
    /// it needn't be for functions that nothing cites.
    #[never_panics]
    pub fn add_crate(&mut self, items: &Items, own: &[Located<'_>], tried: &Stated) -> bool {
        let (mut pending, mut was_needed) = (self.ids(), false);
        for (id, _, error) in &tried.errors {
            if matches!(error, Error::Unsupported(_)) && !items.is_derived_twin(*id) {
                self.causes.insert(*id, *id);
                pending.push(*id);
                was_needed |=
                    !matches!(items.find(*id), Some(it) if matches!(it.kind(), ItemKind::Function(_)));
            }
        }
        if pending.is_empty() {
            return false;
        }

        let mut users = users_among(items, own);
        while let Some(id) = pending.pop() {
            let cause = self.cause_of(id).unwrap_or(id);
            for user in users.remove(&id).unwrap_or(Vec::new()) {
                was_needed = true;
                if !self.has(user) {
                    self.causes.insert(user, cause);
                    pending.push(user);
                }
            }
        }
        was_needed
    }

    /// Adds all of a function's closures or none, given a try at stating them. Says whether it added them.
    #[never_panics]
    pub fn add_closures(&mut self, function: ItemId, made: &[ItemRef<'_>], tried: &Stated) -> bool {
        let mut found = self.cause_of(function);
        for item in made {
            found = found.or(self.cause_in(item.get().table()));
        }
        for (id, _, error) in &tried.errors {
            if matches!(error, Error::Unsupported(_)) {
                found = found.or(Some(*id));
            }
        }

        let Some(cause) = found else {
            return false;
        };
        for item in made {
            self.causes.insert(item.id(), cause);
        }
        true
    }
}

#[never_panics]
fn users_among(items: &Items, own: &[Located<'_>]) -> Users {
    let (mut users, mut by_function) = (BTreeMap::new(), BTreeMap::new());

    // Unlike `own`, these include the closures that functions return.
    for item in items.added() {
        for named in named_in(item.table()) {
            add_user(named, item.id(), &mut users);
        }
    }

    for it in own {
        let id = it.item.id();
        add_relatives(it.item, &mut users);

        // What a function returns and hides has that function's syntax.
        if matches!(it.syntax.kind(), syntax::ItemKind::Function(_)) {
            let start = (it.file, it.syntax.span().start());
            if let Some(other) = by_function.insert(start, id) {
                add_user(id, other, &mut users);
                add_user(other, id, &mut users);
            }
        }
    }
    users
}

/// The parts of an item's header that are items of their own, and so aren't in its table.
#[never_panics]
fn parts_apart<'a>(item: ItemRef<'a>) -> Vec<ItemRef<'a>> {
    let mut parts = Vec::new();
    match &item.kind() {
        KindRef::Trait(of) => {
            for it in of.constants() {
                parts.push(it.item);
            }
            for part in &of.parts() {
                if let PartRef::Family(family) = part {
                    parts.push(family.item());
                }
            }
        }
        KindRef::Impl(it) => {
            if let Some(of) = &it.trait_of() {
                for index in 0..of.get().parts().len() {
                    if let Some((_, hidden)) = &it.hidden_impl(index) {
                        parts.push(hidden.implementation.item());
                    }
                }
            }
        }
        KindRef::Function(it) => {
            for witness in it.returned_witnesses() {
                parts.push(witness.item());
            }
        }
        _ => {}
    }
    parts
}

/// Adds the ties that an item's table doesn't show.
#[never_panics]
fn add_relatives(item: ItemRef<'_>, users: &mut Users) {
    let (items, id) = (item.items().get(), item.id());
    for part in parts_apart(item) {
        add_user(part.id(), id, users);
    }

    if let Some((owner, _)) = item.get().constant() {
        add_owner(items, id, owner, users);
    }
    match &item.kind() {
        KindRef::Function(function) => add_owner(items, id, function.get().owner(), users),
        KindRef::Impl(it) if let Some(ty) = shaped_by(*it) => add_user(id, ty, users),
        _ => {}
    }
}

/// The type whose statement would say something else without this impl, or lack a goal.
#[never_panics]
fn shaped_by(implementation: ImplRef<'_>) -> Option<ItemId> {
    let Head::Named(ty) = implementation.self_ty().head() else {
        return None;
    };
    match implementation.trait_of()?.item().lang()? {
        LangItem::Owns
        | LangItem::Model
        | LangItem::Copy
        | LangItem::Send
        | LangItem::Sync
        | LangItem::Unpin => Some(ty),
        _ => None,
    }
}

/// A trait and its impls cite their members.
#[never_panics]
fn add_owner(items: &Items, member: ItemId, owner: Owner, users: &mut Users) {
    let (owner, cites_it) = match owner {
        Owner::Module => return,
        Owner::Final(id) => (id, false),
        Owner::Trait(id, _) => (id, true),
        Owner::Impl(id) => (id, is_of_a_trait(items, id)),
    };
    add_user(owner, member, users);
    if cites_it {
        add_user(member, owner, users);
    }
}

#[never_panics]
pub fn is_of_a_trait(items: &Items, id: ItemId) -> bool {
    let Some(item) = items.find(id) else {
        return false;
    };
    matches!(item.kind(), ItemKind::Impl(it) if it.implements().is_some())
}

#[never_panics]
fn add_user(needed: ItemId, user: ItemId, users: &mut Users) {
    let mut all = users.remove(&needed).unwrap_or(Vec::new());
    all.push(user);
    users.insert(needed, all);
}

#[never_panics]
pub(crate) fn named_in(table: &Table) -> Vec<ItemId> {
    let mut named = Vec::new();
    for index in 0..table.len() {
        match table.head_at(Ty::from_index(index)) {
            Head::Named(id) | Head::Impl(id) | Head::Bound { trait_id: id, .. } => named.push(id),
            _ => {}
        }
    }
    named
}
