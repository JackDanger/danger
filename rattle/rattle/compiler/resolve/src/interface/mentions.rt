// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which items of an interface mention an id. Only an update asks, and all dependents share the answer.

use super::{Interface, push_mentions};
use base::ItemId;
use memo::{Memo, Suits};
use types::{Item, ItemKind};

/// An id, and an item that mentions it, sorted.
#[derive(Drop)]
struct Pairs {
    all: Vec<(ItemId, ItemId)>,
}

impl Suits<()> for Pairs {
    ghost suits = { λ _ _. Unit {0} };
}

#[derive(Drop)]
pub(super) struct Mentions {
    pairs: Memo<(), Pairs>,
}

impl Mentions {
    pub(super) fn new() -> Self {
        Mentions {
            pairs: Memo::new(&()),
        }
    }
}

impl Interface {
    pub(crate) fn push_mentioning(&self, id: ItemId, out: &mut Vec<ItemId>) {
        let memo = &self.indexed.mentions.pairs;
        let pairs = match memo.get() {
            Some(it) => it,
            None => memo.fill(pairs_of(self.items())),
        };
        let mut next = pairs.all.partition_point(|it| it.0 < id);
        while let Some(&(mentioned, item)) = pairs.all.get(next) {
            if mentioned != id {
                return;
            }
            out.push(item);
            next += 1;
        }
    }
}

fn pairs_of(items: &[Item]) -> Pairs {
    let (mut all, mut mentioned) = (Vec::new(), Vec::new());
    for item in items {
        mentioned.clear();
        push_needs(item, &mut mentioned);
        all.extend(mentioned.iter().map(|&id| (id, item.id())));
    }
    all.sort_unstable();
    all.dedup();
    Pairs { all }
}

/// What the item changes with. An inherent impl's members are looked up one at a time.
pub(crate) fn push_needs(item: &Item, ids: &mut Vec<ItemId>) {
    push_mentions(item, ids);
    if let ItemKind::Impl(it) = item.kind()
        && it.implements().is_none()
    {
        ids.retain(|id| !it.members().contains(id));
    }
}
