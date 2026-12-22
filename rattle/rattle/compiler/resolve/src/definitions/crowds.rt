// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The traits that a method call has to try, where many of the crate's own have a method of that name.
//!
//! A *plain* trait can hold of a type only by an impl for its head, or by an assumption.

use crate::definitions::index::{Index, member_key};
use crate::terms::trait_of;
use base::ItemId;
use limits::MAX_SCANNED_TRAITS;
use std::collections::{HashMap, HashSet};
use types::{Head, Item, ItemKind, Items, Receiver};

/// Positions are those in [`Index::traits_with`]. A key is a hash, so a list may have more.
#[derive(Drop)]
pub(crate) struct Crowds {
    /// By the name's hash, the traits that aren't plain.
    always: HashMap<ItemId, Vec<usize>>,
    /// The plain ones, by [`member_key`] for each of their impls, and by their method's id.
    plain: HashMap<ItemId, Vec<usize>>,
    /// By the name's hash, the traits whose method takes a value.
    by_value: HashMap<ItemId, Vec<usize>>,
}

impl Crowds {
    pub(crate) fn new() -> Self {
        Crowds {
            always: HashMap::new(),
            plain: HashMap::new(),
            by_value: HashMap::new(),
        }
    }

    /// Only this crate can implement its traits.
    pub(crate) fn of(items: &Items, index: &Index) -> Self {
        let (mut crowds, names) = (Crowds::new(), crowded_names(items, index));
        if names.is_empty() {
            return crowds;
        }
        let (heads, (methods, by_value)) = (heads_by_trait(items), plain_methods(items));
        for name in names {
            let (key, mut always) = (ItemId::root(name), Vec::new());
            for (position, &id) in index.traits_with(key).iter().enumerate() {
                match heads.get(&id) {
                    Some(Some(listed)) if methods.contains(&id.child(name)) => {
                        crowds.add_plain(position, id.child(name), name, listed);
                        if by_value.contains(&id.child(name)) {
                            crowds.by_value.entry(key).or_default().push(position);
                        }
                    }
                    _ => always.push(position),
                }
            }
            crowds.always.insert(key, always);
        }
        crowds
    }

    fn add_plain(&mut self, position: usize, method: ItemId, name: &str, heads: &[Head]) {
        self.plain.entry(method).or_default().push(position);
        for &head in heads {
            let key = member_key(head, name);
            self.plain.entry(key).or_default().push(position);
        }
    }

    #[inline]
    pub(crate) fn has(&self, name: &str) -> bool {
        !self.always.is_empty() && self.always.contains_key(&ItemId::root(name))
    }

    /// In order, those that may hold of a type with one of the heads, given what is assumed.
    pub(crate) fn positions(&self, name: &str, heads: &[Head], assumed: &[ItemId]) -> Vec<usize> {
        let mut found = Vec::new();
        add_listed(&mut found, &self.always, ItemId::root(name));
        for &head in heads {
            add_listed(&mut found, &self.plain, member_key(head, name));
        }
        for &id in assumed {
            add_listed(&mut found, &self.plain, id.child(name));
        }
        found.sort_unstable();
        found.dedup();
        found
    }

    /// The plain traits whose method of this name takes a value.
    pub(crate) fn by_value(&self, name: &str) -> &[usize] {
        match self.by_value.get(&ItemId::root(name)) {
            Some(list) => list.as_slice(),
            None => &[],
        }
    }

    /// Starts over if a new item could make an answer incomplete.
    pub(crate) fn note(&mut self, item: &Item) {
        if !self.always.is_empty() && !matches!(item.kind(), ItemKind::Type(_)) {
            *self = Crowds::new();
        }
    }
}

fn add_listed(found: &mut Vec<usize>, lists: &HashMap<ItemId, Vec<usize>>, key: ItemId) {
    if let Some(list) = lists.get(&key) {
        found.extend_from_slice(list);
    }
}

fn crowded_names<'a>(items: &'a Items, index: &Index) -> HashSet<&'a str> {
    let mut names = HashSet::new();
    for item in items.added() {
        if let ItemKind::Function(signature) = item.kind()
            && signature.owner().enclosing_trait().is_some()
            && index.traits_with(ItemId::root(item.name())).len() > MAX_SCANNED_TRAITS
        {
            names.insert(item.name());
        }
    }
    names
}

/// The crate's traits, with the heads of their impls, or `None` if one of those may fit other heads.
fn heads_by_trait(items: &Items) -> HashMap<ItemId, Option<Vec<Head>>> {
    let mut heads = HashMap::new();
    for item in items.added() {
        if matches!(item.kind(), ItemKind::Trait(_))
            && !item.is_in_library()
            && item.lang().is_none()
        {
            heads.insert(item.id(), Some(Vec::new()));
        }
    }
    for item in items.added() {
        if let Some((trait_id, head)) = implemented(item)
            && let Some(entry) = heads.get_mut(&trait_id)
        {
            match (entry.as_mut(), head) {
                (Some(listed), Some(head)) => listed.push(head),
                _ => *entry = None,
            }
        }
    }
    heads
}

fn implemented(item: &Item) -> Option<(ItemId, Option<Head>)> {
    let ItemKind::Impl(it) = item.kind() else {
        return None;
    };
    let table = item.own_table();
    let trait_id = trait_of(table.head_at(it.implements()?))?;
    let head = table.head_at(it.self_ty());
    let fits_others = matches!(head, Head::Parameter(_) | Head::Part(_))
        || !item.generics().maybe_sized().is_empty();
    Some((trait_id, (!fits_others).then_some(head)))
}

/// Also gives those that take a value. One that takes `self` in a pointer isn't plain.
fn plain_methods(items: &Items) -> (HashSet<ItemId>, HashSet<ItemId>) {
    let (mut methods, mut by_value) = (HashSet::new(), HashSet::new());
    for item in items.added() {
        if let ItemKind::Function(signature) = item.kind()
            && signature.owner().enclosing_trait().is_some()
        {
            if signature.receiver() != Some(Receiver::Value) {
                methods.insert(item.id());
            } else if takes_self_itself(item) {
                methods.insert(item.id());
                by_value.insert(item.id());
            }
        }
    }
    (methods, by_value)
}

fn takes_self_itself(item: &Item) -> bool {
    let ItemKind::Function(signature) = item.kind() else {
        return false;
    };
    let table = item.own_table();
    match table.children_at(signature.ty()).get(1) {
        Some(&first) => matches!(table.head_at(first), Head::Parameter(_)),
        None => false,
    }
}
