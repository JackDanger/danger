// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types that contain each other have to do so at the same levels.

ghost { from Rattle.types.specs.Table use Has };

use crate::inferred::field_types;
use crate::scope::declared_levels;
use base::{ItemId, SmallVec};
use std::collections::{HashMap, HashSet};
use types::{Head, Item, ItemKind, Items, Level, Table, Ty, levels_at};
use walk::Preorder;

type Levels = Vec<Option<Level>>;

/// Whether the type, or one that both contains it and is contained in it, is there at two lists of levels.
pub(super) fn changes_levels(items: &Items, start: &Item) -> bool {
    let own = declared_levels(start.generics().levels().len());
    if own.is_empty() {
        return false;
    }

    let ring = ring_of(items, start);
    let (mut found, mut left): (HashMap<ItemId, Levels>, _) = (HashMap::new(), vec![start.id()]);
    found.insert(start.id(), own.as_slice().to_vec());
    while let Some(id) = left.pop() {
        let (Some(item), Some(outer)) = (items.find(id), found.get(&id).cloned()) else {
            continue;
        };
        for &(inner, ty) in mentions(item).as_slice() {
            if !ring.contains(&inner) {
                continue;
            }
            let levels = instance(items, inner, item.table().levels(ty), &outer);
            match found.get(&inner) {
                Some(earlier) if *earlier != levels => return true,
                Some(_) => {}
                None => {
                    found.insert(inner, levels);
                    left.push(inner);
                }
            }
        }
    }
    false
}

fn instance(items: &Items, id: ItemId, written: &[Option<Level>], outer: &Levels) -> Levels {
    let bare = Some(Level::LOGIC);
    let mut levels = levels_at(written, outer, bare).as_slice().to_vec();
    if let Some(item) = items.find(id) {
        levels.resize(item.generics().levels().len(), bare);
    }
    levels
}

/// The types that it leads to, and that lead back to it.
fn ring_of(items: &Items, start: &Item) -> HashSet<ItemId> {
    let mut holders: HashMap<ItemId, Vec<ItemId>> = HashMap::new();
    let mut left = vec![start.id()];
    while let Some(id) = left.pop() {
        let Some(item) = items.find(id) else {
            continue;
        };
        for &(inner, _) in mentions(item).as_slice() {
            if !holders.contains_key(&inner) && inner != start.id() {
                left.push(inner);
            }
            holders.entry(inner).or_insert(Vec::new()).push(id);
        }
    }

    let mut ring = HashSet::new();
    left.push(start.id());
    while let Some(id) = left.pop() {
        if ring.insert(id)
            && let Some(outer) = holders.get(&id)
        {
            left.extend_from_slice(outer);
        }
    }
    ring
}

/// Each struct or enum in its fields' types.
fn mentions(item: &Item) -> SmallVec<(ItemId, Ty)> {
    let (mut found, table) = (SmallVec::new(), item.own_table());
    let ItemKind::Type(definition) = item.kind() else {
        return found;
    };
    for &field in &field_types(definition) {
        if table.has(field) {
            add_mentions(table, field, &mut found);
        }
    }
    found
}

fn add_mentions(table: &Table, ty: Ty, found: &mut SmallVec<(ItemId, Ty)>)
    requires { Has table.now ty }
{
    let mut walk = Preorder::new(ty);
    while let Some(part) = walk.next() {
        if let Head::Named(id) = table.head_at(part) {
            found.push((id, part));
        }
        walk.enter(table.children_at(part));
    }
}
