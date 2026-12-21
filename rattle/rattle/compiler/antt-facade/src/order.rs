// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The strongly connected components of a graph, by Kosaraju's algorithm.

/// Each component comes after those that it has an edge to. `edges[node]` are a node's successors.
pub(crate) fn cycles_in_order(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut reversed = vec![Vec::new(); edges.len()];
    for (from, successors) in edges.iter().enumerate() {
        successors.iter().for_each(|&to| reversed[to].push(from));
    }

    let mut seen = vec![false; edges.len()];
    let finished =
        Vec::from_iter((0..edges.len()).flat_map(|node| postorder(edges, node, &mut seen)));

    seen.fill(false);
    let components = finished
        .iter()
        .rev()
        .map(|&node| postorder(&reversed, node, &mut seen));
    let mut components = Vec::from_iter(components.filter(|component| !component.is_empty()));

    components.reverse();
    components.iter_mut().for_each(|component| component.sort());
    components
}

/// Visits the nodes that `start` reaches and that weren't seen before.
pub(crate) fn postorder(edges: &[Vec<usize>], start: usize, seen: &mut [bool]) -> Vec<usize> {
    let mut order = Vec::new();
    let mut pending = vec![(start, false)];

    while let Some((node, is_finished)) = pending.pop() {
        if is_finished {
            order.push(node);
        } else if !std::mem::replace(&mut seen[node], true) {
            pending.push((node, true));
            pending.extend(edges[node].iter().map(|&next| (next, false)));
        }
    }
    order
}
