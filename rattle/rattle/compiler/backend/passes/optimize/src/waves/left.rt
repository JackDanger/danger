// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the calls that are left once every function is optimized.

use super::jobs::Jobs;
use super::node::Done;
use crate::finished::Finished;
use crate::heuristics::NodeId;
use base::ItemId;
use std::collections::HashMap;

/// A function of up to this cost may be optimized again in any program.
const ORDINARY_COST: u64 = 1500;

/// A dearer one may be if its cost, times the whole program's, is within this.
const MOST_PRODUCT: u64 = 4_000_000_000;

#[derive(Drop)]
pub struct Left {
    /// How many calls and pointers lead to each node. Those from outside count as one.
    pub callers: Vec<u32>,
    /// The nodes that are reached, call in a loop what may be inlined, and aren't too dear.
    pub callers_in_loops: Vec<NodeId>,
}

#[derive(Drop)]
struct Reached {
    callers: Vec<u32>,
    /// With their costs.
    callers_in_loops: Vec<(NodeId, u32)>,
    cost: u64,
}

pub fn calls_left(jobs: &Jobs<'_, '_>, done: &[Done], finished: &[Option<&Finished>]) -> Left {
    let mut reached = Reached {
        callers: vec![0; jobs.jobs.len()],
        callers_in_loops: Vec::new(),
        cost: 0,
    };
    let (mut waiting, mut work) = (HashMap::new(), Vec::new());
    'done: for it in done {
        waiting.insert(it.id.to_bits(), it);
        if is_root(jobs, it.node) {
            reached.count(it.node);
            work.push(it.id.to_bits());
        }
    }
    while let Some(id) = work.pop() {
        if let Some(it) = waiting.remove(&id) {
            reached.add(jobs, it, finished);
            work.extend_from_slice(&it.leads_to);
        }
    }
    reached.into_left()
}

/// A crate's functions may have callers in other crates.
fn is_root(jobs: &Jobs<'_, '_>, id: NodeId) -> bool {
    if id >= jobs.plan.node_count() {
        return false;
    }
    let node = jobs.plan.node(id);
    let is_open = node.caller_count == 0 || !jobs.plan.budget().sees_all_calls;
    (node.parent.is_none() && is_open) || jobs.plan.is_exposed(node.instance)
}

/// Its passes are slow.
fn is_large(jobs: &Jobs<'_, '_>, id: NodeId) -> bool {
    id < jobs.plan.node_count() && jobs.plan.is_large(id)
}

impl Reached {
    fn into_left(self) -> Left {
        let Reached {
            callers,
            callers_in_loops: all,
            cost,
        } = self;
        let most = ORDINARY_COST.max(MOST_PRODUCT / cost.max(1));
        let mut callers_in_loops = Vec::new();
        for (node, own) in all {
            if own as u64 <= most {
                callers_in_loops.push(node);
            }
        }
        callers_in_loops.sort();
        Left {
            callers,
            callers_in_loops,
        }
    }

    fn count(&mut self, node: NodeId) {
        if let Some(count) = self.callers.get_mut(node as usize) {
            *count = count.saturating_add(1);
        }
    }

    fn add(&mut self, jobs: &Jobs<'_, '_>, caller: &Done, finished: &[Option<&Finished>]) {
        let cost = caller.source.summary.cost;
        self.cost = self.cost.saturating_add(cost as u64);
        'all: for id in caller.leads_to.as_slice() {
            if let Some(node) = jobs.plan.find(ItemId::from_bits(*id)) {
                self.count(node);
            }
        }
        if is_large(jobs, caller.node) {
            return;
        }
        'looped: for id in caller.looped.as_slice() {
            if let Some(node) = jobs.plan.find(ItemId::from_bits(*id))
                && let Some(Some(callee)) = finished.get(node as usize)
                && callee.summary.last_size.is_some()
                && !callee.summary.hint.is_never()
            {
                self.callers_in_loops.push((caller.node, cost));
                return;
            }
        }
    }
}
