// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The strongly connected components of the graph, by Kosaraju's algorithm.

use crate::graph::Node;

/// Each component comes after those that it calls.
pub fn in_order(nodes: &[Node<'_>]) -> Vec<Vec<usize>> {
    let callees: Vec<Vec<usize>> = nodes.iter().map(|it| it.callees.clone()).collect();
    let mut callers: Vec<Vec<usize>> = nodes.iter().map(|_| Vec::new()).collect();
    for (caller, node) in nodes.iter().enumerate() {
        for callee in &node.callees {
            if let Some(own) = callers.get_mut(*callee) {
                own.push(caller);
            }
        }
    }

    let (mut seen, mut finished) = (vec![false; nodes.len()], Vec::new());
    for start in 0..nodes.len() {
        finished.append(&mut postorder(&callees, start, &mut seen));
    }

    let (mut seen, mut components) = (vec![false; nodes.len()], Vec::new());
    while let Some(start) = finished.pop() {
        let component = postorder(&callers, start, &mut seen);
        if !component.is_empty() {
            components.push(component);
        }
    }
    components.reverse();
    components
}

/// Visits the nodes that `start` reaches and that weren't seen before.
fn postorder(edges: &[Vec<usize>], start: usize, seen: &mut [bool]) -> Vec<usize> {
    let (mut order, mut pending) = (Vec::new(), vec![(start, false)]);

    while let Some((node, is_finished)) = pending.pop() {
        if is_finished {
            order.push(node);
        } else if let (Some(is_seen), Some(next)) = (seen.get_mut(node), edges.get(node))
            && !*is_seen
        {
            *is_seen = true;
            pending.push((node, true));
            pending.extend(next.iter().map(|it| (*it, false)));
        }
    }
    order
}
