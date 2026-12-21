// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the checks start from. A mistake here only makes them fail.

use super::items::{Items, always_stays};
use crate::linked::Linked;
use apply::by_id::find;
use base::ItemId;
use codegen::Unit;
use std::collections::HashSet;

pub(crate) fn declared_in(code: &codegen::Linked) -> HashSet<u64> {
    let mut ids = HashSet::new();
    'units: for unit in code.units() {
        'declarations: for named in unit.declarations() {
            ids.insert(named.id().to_bits());
        }
    }
    ids
}

/// What `main` and the statics reach. A build of the whole program has listed that.
pub(crate) fn kept(items: &Items<'_, '_>, crates: &[Unit], linked: &Linked) -> HashSet<u64> {
    let mut kept = HashSet::with_capacity(linked.reached().len());
    'listed: for id in linked.reached() {
        kept.insert(id.to_bits());
    }
    if kept.contains(&linked.code().main().to_bits()) {
        return kept;
    }
    kept.clear();

    let mut pending = roots(crates, linked.code().main());
    'search: while let Some(id) = pending.pop() {
        if kept.insert(id.to_bits()) {
            add_names(items, id, &mut pending);
        }
    }
    kept
}

fn roots(crates: &[Unit], main: ItemId) -> Vec<ItemId> {
    let mut roots = vec![main];
    'crates: for unit in crates {
        'declarations: for named in unit.declarations() {
            if always_stays(named.item()) {
                roots.push(named.id());
            }
        }
    }
    roots
}

fn add_names(items: &Items<'_, '_>, id: ItemId, out: &mut Vec<ItemId>) {
    if let Some(function) = find(&items.changed, id).or(find(&items.functions, id)) {
        pruning::add_function(function.get(), out);
    } else if let Some(declaration) = find(&items.declarations, id) {
        pruning::add_declaration(declaration.get(), out);
    }
}
