// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Impls of traits that have come, gone or changed.
//!
//! Such an impl matters only where a goal on its trait meets its type. So it affects what reads both
//! something that leads to the type and something that leads to the trait.

use crate::Definitions;
use crate::definitions::crowded::members_key;
use crate::definitions::index::listing_of;
use crate::terms::trait_of;
use crate::update::changes::{
    add_children, has_header_read, has_noted, has_own, push_trait_arguments,
};
use crate::update::dependents::Dependents;
use base::{ItemId, KeyFilter};
use std::collections::HashSet;
use traits::Impls;
use types::{Head, Item, ItemKind, Owner};

/// `None` is for all keys.
type Side = Option<HashSet<ItemId>>;

#[derive(Drop)]
pub(super) struct Moved {
    asked: KeyFilter,
    is_empty: bool,
    types: Side,
    traits: Side,
}

impl Moved {
    /// It takes what has been asked of the indexes of impls.
    pub(super) fn new(asked: &KeyFilter) -> Self {
        Moved {
            asked: asked.clone(),
            is_empty: true,
            types: Some(HashSet::new()),
            traits: Some(HashSet::new()),
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.is_empty
    }

    pub(super) fn touches(&self, reads: &[ItemId]) -> bool {
        !self.is_empty() && has_any(&self.types, reads) && has_any(&self.traits, reads)
    }

    pub(super) fn may_touch(&self, noted: &KeyFilter) -> bool {
        !self.is_empty()
            && self.types.iter().all(|it| has_noted(it, noted))
            && self.traits.iter().all(|it| has_noted(it, noted))
    }

    /// Two of them may be compared with each other, so they needn't be the same.
    pub(super) fn reaches_own(&self, definitions: &Definitions) -> bool {
        !self.is_empty()
            && self.types.iter().all(|it| has_own(it, definitions))
            && self.traits.iter().all(|it| has_own(it, definitions))
    }

    pub(super) fn reaches_headers(&self, definitions: &Definitions) -> bool {
        let is_reached = |it| has_own(it, definitions) || has_header_read(it, definitions);
        !self.is_empty() && self.types.iter().all(is_reached) && self.traits.iter().all(is_reached)
    }

    pub(super) fn add_children(&mut self, name: &str) {
        if let Some(keys) = &mut self.types {
            add_children(keys, name);
        }
        if let Some(keys) = &mut self.traits {
            add_children(keys, name);
        }
    }

    /// Says whether it takes the item, which has to be a trait's impl.
    pub(super) fn note(&mut self, item: &Item) -> bool {
        let ItemKind::Impl(it) = item.kind() else {
            return false;
        };
        let table = item.own_table();
        let Some(trait_id) = it.implements().and_then(|it| trait_of(table.head_at(it))) else {
            return false;
        };

        if is_ordinary(item) && !may_be_asked(&self.asked, item) {
            return true;
        }
        // Neither side would bound it, but what uses it mentions its trait.
        if is_sized(item)
            && item.is_named_impl()
            && !matches!(table.head_at(it.self_ty()), Head::Named(_))
        {
            return false;
        }
        self.is_empty = false;
        match (&mut self.types, table.head_at(it.self_ty())) {
            (Some(types), Head::Named(_)) => {
                let mut named = Vec::new();
                push_trait_arguments(item, &mut named);
                types.extend(named);
            }
            _ => self.types = None,
        }
        match &mut self.traits {
            Some(traits) if is_ordinary(item) => {
                traits.insert(trait_id);
            }
            _ => self.traits = None,
        }
        true
    }

    /// It is false if they may affect everything.
    pub(super) fn spread(
        &mut self,
        definitions: &Definitions,
        dependents: &mut Dependents,
    ) -> bool {
        if self.is_empty() {
            return true;
        }
        if let Some(traits) = self.traits.take() {
            self.traits = reach_goals(definitions, dependents, traits.into_iter().collect());
        }
        if let Some(types) = self.types.take() {
            self.types = dependents.reach(definitions, types.into_iter().collect(), None);
        }
        self.types.is_some() || self.traits.is_some()
    }
}

fn has_any(side: &Side, reads: &[ItemId]) -> bool {
    match side {
        Some(keys) => reads.iter().any(|it| keys.contains(it)),
        None => true,
    }
}

/// Whether only a goal on its trait finds the impl.
fn is_ordinary(item: &Item) -> bool {
    is_sized(item) && !item.is_named_impl()
}

fn is_sized(item: &Item) -> bool {
    matches!(item.kind(), ItemKind::Impl(it) if it.unsized_trait().is_none())
        && item.generics().maybe_sized().is_empty()
}

/// Whether a look-up may have found the impl, or would now.
fn may_be_asked(asked: &KeyFilter, item: &Item) -> bool {
    let entries = Impls::entries_of(std::slice::from_ref(item));
    listing_of(item).iter().any(|it| asked.may_have(it.0))
        || entries.iter().any(|it| asked.may_have(it.0))
}

/// All that may lead to a goal on these traits. It is `None` if the library has any of it, since the
/// compiler asks for that with no name.
fn reach_goals(
    definitions: &Definitions,
    dependents: &mut Dependents,
    mut pending: Vec<ItemId>,
) -> Side {
    let (items, mut reached) = (definitions.items(), HashSet::new());
    while let Some(id) = pending.pop() {
        if !reached.insert(id) {
            continue;
        }
        if definitions.is_inherited(id) || definitions.forms.mention(id) {
            return None;
        }
        let Some(item) = items.find(id) else {
            continue;
        };
        if item.lang().is_some() || item.is_in_library() {
            return None;
        }

        match item.kind() {
            ItemKind::Trait(it) => {
                pending.extend_from_slice(it.methods());
                pending.extend_from_slice(it.constants());
                pending.extend_from_slice(it.final_methods());
            }
            ItemKind::Impl(it) => {
                pending.extend_from_slice(it.members());
                if let Some(bound) = it.implements() {
                    if !is_ordinary(item) {
                        return None;
                    }
                    pending.extend(trait_of(item.own_table().head_at(bound)));
                }
            }
            _ if is_member(item) => {
                reached.insert(ItemId::root(item.name()));
                reached.insert(members_key(item.name()));
                continue;
            }
            _ => {}
        }
        dependents.push_of(definitions, id, &mut pending);
    }
    Some(reached)
}

/// A member is looked up by its name, and nothing but its owner mentions it.
fn is_member(item: &Item) -> bool {
    match item.kind() {
        ItemKind::Function(it) => !matches!(it.owner(), Owner::Module),
        _ => matches!(item.constant(), Some((owner, _)) if !matches!(owner, Owner::Module)),
    }
}
