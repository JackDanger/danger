// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The strongly connected components of a graph of items, by Kosaraju's algorithm.

use base::ItemId;
use std::collections::{BTreeMap, BTreeSet};

/// Each item's successors. An item that has none needn't be a key.
pub type Edges = BTreeMap<ItemId, Vec<ItemId>>;

/// Each component comes after those that it has an edge to.
pub fn in_order(edges: &Edges) -> Vec<Vec<ItemId>> {
    let mut reversed = Edges::new();
    for (from, successors) in edges {
        for to in successors {
            reversed.entry(*to).or_insert(Vec::new()).push(*from);
        }
    }

    let mut seen = BTreeSet::new();
    let mut finished = Vec::new();
    for node in edges.keys() {
        finished.append(&mut postorder(edges, *node, &mut seen));
    }

    let mut seen = BTreeSet::new();
    let mut components = Vec::new();
    while let Some(node) = finished.pop() {
        let component = postorder(&reversed, node, &mut seen);
        if !component.is_empty() {
            components.push(component);
        }
    }
    components.reverse();
    components
}

/// Visits the nodes that `start` reaches and that weren't seen before.
fn postorder(edges: &Edges, start: ItemId, seen: &mut BTreeSet<ItemId>) -> Vec<ItemId> {
    let mut order = Vec::new();
    let mut pending = vec![(start, false)];

    while let Some((node, is_finished)) = pending.pop() {
        if is_finished {
            order.push(node);
        } else if seen.insert(node) {
            pending.push((node, true));
            if let Some(successors) = edges.get(&node) {
                pending.extend(successors.iter().map(|next| (*next, false)));
            }
        }
    }
    order
}
