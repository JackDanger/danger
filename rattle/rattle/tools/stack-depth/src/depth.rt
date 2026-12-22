// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The cycles of calls, and the deepest stack.

use crate::components;
use crate::graph::Node;
use std::collections::{BTreeMap, BTreeSet};

/// The names of the functions in one cycle of calls, sorted.
pub type Cycle<'a> = Vec<&'a str>;

#[derive(Drop)]
pub struct Measured<'a> {
    pub cycles: BTreeSet<Cycle<'a>>,
    /// The deepest stack, outermost call first, with the bytes from each call down. A cycle shows as
    /// one of its functions.
    pub deepest: Vec<(&'a str, u64)>,
}

/// `turns` says how often each cycle's frames can be on a stack at once. Others count once.
pub fn measure<'a>(nodes: &[Node<'a>], turns: &BTreeMap<Cycle<'a>, u64>) -> Measured<'a> {
    let mut cycles = BTreeSet::new();
    let mut depths = vec![Depth::default(); nodes.len()];

    for component in components::in_order(nodes) {
        let (mut names, mut bytes, mut next) = (BTreeSet::new(), 0_u64, None);
        let mut is_cycle = component.len() > 1;

        for member in &component {
            let Some(node) = nodes.get(*member) else {
                continue;
            };
            names.insert(node.name);
            bytes = bytes.saturating_add(node.frame_bytes);
            is_cycle |= node.callees.contains(member);
            // The component's own depths are still zero.
            for callee in &node.callees {
                next = deeper(next, *callee, &depths);
            }
        }

        if is_cycle {
            let cycle: Cycle<'a> = names.into_iter().collect();
            bytes = bytes.saturating_mul(turns.get(&cycle).copied().unwrap_or(1));
            cycles.insert(cycle);
        }
        let bytes = bytes.saturating_add(bytes_from(next, &depths));
        for member in component {
            if let Some(depth) = depths.get_mut(member) {
                *depth = Depth { bytes, next };
            }
        }
    }

    Measured {
        cycles,
        deepest: deepest(nodes, &depths),
    }
}

#[derive(Clone, Copy, Default)]
struct Depth {
    bytes: u64,
    /// The callee outside this node's cycle whose stack is deepest.
    next: Option<usize>,
}

fn bytes_from(node: Option<usize>, depths: &[Depth]) -> u64 {
    node.and_then(|it| depths.get(it)).map_or(0, |it| it.bytes)
}

fn deeper(best: Option<usize>, other: usize, depths: &[Depth]) -> Option<usize> {
    if bytes_from(Some(other), depths) > bytes_from(best, depths) {
        Some(other)
    } else {
        best
    }
}

/// It may start at any function, so it covers every thread's stack.
fn deepest<'a>(nodes: &[Node<'a>], depths: &[Depth]) -> Vec<(&'a str, u64)> {
    let (mut path, mut next) = (Vec::new(), None);
    for node in 0..nodes.len() {
        next = deeper(next, node, depths);
    }

    while let Some(at) = next
        && let (Some(node), Some(depth)) = (nodes.get(at), depths.get(at))
    {
        path.push((node.name, depth.bytes));
        next = depth.next;
    }
    path
}
