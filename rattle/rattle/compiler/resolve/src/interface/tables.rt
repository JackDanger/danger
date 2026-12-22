// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What each dependent would otherwise work out from an interface's items.

use super::{List, push_anchors, push_header_mentions};
use crate::definitions::index::{inherent_members, listing_of, member_key};
use base::{ItemId, Name};
use traits::Impls;
use types::{Item, LangItem, Listings, StoredLists};

/// The entries that some of the items give each table.
#[derive(Drop)]
pub(super) struct Entries {
    index: Vec<(ItemId, ItemId)>,
    impls: Vec<(ItemId, ItemId)>,
    homes: Vec<(ItemId, ItemId)>,
    langs: Vec<(LangItem, ItemId)>,
    crates: Vec<Name>,
}

/// The same, as a file has them.
pub(super) type Saved = (
    (StoredLists, (StoredLists, StoredLists)),
    (List<(LangItem, ItemId)>, List<Name>),
);

#[derive(Clone, Copy)]
pub(super) enum Table {
    Index,
    Impls,
    Homes,
}

pub(super) const TABLES: [Table; 3] = [Table::Index, Table::Impls, Table::Homes];

/// All of an interface's items, and their ids.
#[derive(Clone, Copy)]
pub(super) struct Sorted<'a> {
    pub(super) ids: &'a [ItemId],
    pub(super) items: &'a [Item],
}

impl<'a> Sorted<'a> {
    pub(super) fn find(self, id: ItemId) -> Option<&'a Item> {
        let index = self.ids.partition_point(|it| it.to_bits() < id.to_bits());
        self.items.get(index).filter(|it| it.id() == id)
    }

    /// As `homes_of_impl`. An interface may lack the items that it was given.
    fn homes(self, item: &Item) -> Vec<ItemId> {
        let is_own = |id: &ItemId| matches!(self.find(*id), Some(it) if it.krate() == item.krate());
        let mut homes = Vec::new();
        push_anchors(item, &mut homes);
        homes.retain(is_own);
        homes.truncate(1);
        if homes.is_empty() {
            push_header_mentions(item, &mut homes);
            homes.retain(is_own);
        }
        homes
    }
}

impl Entries {
    pub(super) fn of(items: &[Item], all: Sorted<'_>) -> Self {
        let mut entries = Entries {
            index: Vec::new(),
            impls: Impls::entries_of(items),
            homes: Vec::new(),
            langs: Vec::new(),
            crates: Vec::new(),
        };
        for item in items {
            entries.add(item, &all.homes(item));
            entries.list_members(item, all);
        }
        entries
    }

    pub(super) fn save(self, ids: &[ItemId]) -> Saved {
        let Entries {
            index,
            impls,
            homes,
            langs,
            crates,
        } = self;
        (
            (
                Listings::stored(index, ids),
                (Listings::stored(impls, ids), Listings::stored(homes, ids)),
            ),
            (List::from_vec(langs), List::from_vec(crates)),
        )
    }

    fn add(&mut self, item: &Item, homes: &[ItemId]) {
        self.index.extend(listing_of(item));
        for &id in homes {
            self.homes.push((id, item.id()));
        }
        if let Some(lang) = item.lang() {
            self.langs.push((lang, item.id()));
        }
        add_name(&mut self.crates, item.krate());
    }

    fn list_members(&mut self, item: &Item, all: Sorted<'_>) {
        let Some((head, members)) = inherent_members(item) else {
            return;
        };
        for &member in members {
            if let Some(found) = all.find(member) {
                self.index.push((member_key(head, found.name()), item.id()));
            }
        }
    }

    fn in_table(&self, table: Table) -> &[(ItemId, ItemId)] {
        match table {
            Table::Index => &self.index,
            Table::Impls => &self.impls,
            Table::Homes => &self.homes,
        }
    }
}

pub(super) fn ids_of(items: &[Item]) -> Vec<ItemId> {
    let mut ids = Vec::with_capacity(items.len());
    for item in items {
        ids.push(item.id());
    }
    ids
}

pub(super) fn fill(table: Table, all: &[Entries]) -> Listings {
    let mut pairs = Vec::new();
    for entries in all {
        pairs.extend_from_slice(entries.in_table(table));
    }
    Listings::new(pairs)
}

pub(super) fn langs_and_crates(all: &[Entries]) -> (Vec<(LangItem, ItemId)>, Vec<Name>) {
    let (mut langs, mut crates) = (Vec::new(), Vec::new());
    for entries in all {
        langs.extend_from_slice(&entries.langs);
        for name in &entries.crates {
            add_name(&mut crates, name.as_str());
        }
    }
    (langs, crates)
}

fn add_name(names: &mut Vec<Name>, name: &str) {
    if !has_name(names, name) {
        names.push(Name::new(name));
    }
}

pub(crate) fn has_name(names: &[Name], name: &str) -> bool {
    for it in names {
        if it.as_str() == name {
            return true;
        }
    }
    false
}
