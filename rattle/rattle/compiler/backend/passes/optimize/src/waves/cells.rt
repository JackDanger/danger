// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each node's result, which any thread may wait for.

ghost { from Rattle.mir_optimizer.specs.Traversal.Taming use IsWalkable };
ghost { from Rattle.mir_optimizer.specs.Waves.Jobs use IsListed, IsResultOf, IsSettled };
ghost { from RattleLemmas.Options use IfSome };

use crate::finished::Finished;
use crate::heuristics::NodeId;
use crate::waves::Jobs;
use crate::waves::node::Done;
use base::ItemId;
use std::sync::{Arc, OnceLock};

#[derive(Drop)]
struct Claimed<'p, 'l> {
    made_for: Arc<&'p Jobs<'p, 'l>>,
    node: NodeId,
    source: Finished,
    /// The nodes that a caller meets if it inlines this.
    brings: Vec<NodeId>,
    ghost is_walkable: { IsWalkable source.function },
    ghost is_result: { IsResultOf (made_for).now node source },
}

#[derive(Drop)]
pub struct Cells<'p, 'l> {
    pub jobs: &'p Jobs<'p, 'l>,
    /// A cell keeps no facts about its contents, so each result holds a clone of this.
    made_for: Arc<&'p Jobs<'p, 'l>>,
    cells: Vec<OnceLock<Option<Claimed<'p, 'l>>>>,
    ghost same_jobs: { (made_for).now ≡ jobs.now },
}

impl<'p, 'l> Cells<'p, 'l> {
    pub fn new(jobs: &'p Jobs<'p, 'l>) -> Self
        ensures { result.jobs.now ≡ jobs.now }
    {
        let mut cells = Vec::with_capacity(jobs.jobs.len());
        for _node in 0..jobs.jobs.len() {
            cells.push(OnceLock::new());
        }
        Cells {
            jobs,
            made_for: Arc::new(jobs),
            cells,
        }
    }

    #[partial]
    #[never_panics]
    pub fn fill(&self, done: &Done)
        requires listed { IsListed self.now.jobs.now done.now }
        requires settled { IsSettled self.now.jobs.now done.now }
    {
        let claimed = Claimed {
            made_for: self.made_for.clone(),
            node: done.node,
            source: Finished {
                function: done.source.function.clone(),
                summary: done.source.summary,
            },
            brings: self.brought_by(done),
        };
        if let Some(cell) = self.cells.get(done.node as usize) {
            let _ = cell.set(Some(claimed));
        }
    }

    fn brought_by(&self, done: &Done) -> Vec<NodeId> {
        let mut nodes = Vec::new();
        if done.source.summary.size.is_some() {
            for id in done.leads_to.as_slice() {
                nodes.extend(self.jobs.plan.find(ItemId::from_bits(*id)));
            }
        }
        nodes
    }

    /// The node gets no result, unless it has one.
    #[partial]
    #[never_panics]
    pub fn close(&self, node: NodeId) {
        if let Some(cell) = self.cells.get(node as usize) {
            let _ = cell.set(None);
        }
    }

    /// The node's cell has to be filled or closed by a thread that doesn't wait for this one.
    #[partial]
    #[never_panics]
    pub fn wait(&self, node: NodeId) -> Option<(&Finished, &[NodeId])>
        ensures {
            IfSome result λ it.
              IsWalkable it.0.now.function × IsResultOf self.now.jobs.now node it.0.now
        }
    {
        let cell = self.cells.get(node as usize)?;
        let Some(it) = cell.wait() else {
            return None;
        };
        if it.node != node || !Arc::ptr_eq(&it.made_for, &self.made_for) {
            return None;
        }
        Some((&it.source, it.brings.as_slice()))
    }

    /// The nodes of the batches from `first` on that have ended, up to one that hasn't or is of this wave.
    pub fn ended(
        &self,
        batches: &[(u32, Vec<NodeId>)],
        first: &mut usize,
        wave: u32,
    ) -> Vec<NodeId> {
        let mut ended = Vec::new();
        for (own, nodes) in batches.iter().skip(*first) {
            if *own >= wave || !nodes.iter().all(|node| self.is_set(*node)) {
                break;
            }
            ended.extend_from_slice(nodes);
            *first = first.saturating_add(1);
        }
        ended
    }

    fn is_set(&self, node: NodeId) -> bool {
        matches!(self.cells.get(node as usize), Some(it) if it.get().is_some())
    }

    #[partial]
    #[never_panics]
    pub fn have_results(&self) -> Vec<bool>
        ensures { length result ≡ length self.now.jobs.now.jobs }
    {
        let mut have = Vec::with_capacity(self.jobs.jobs.len());
        for node in 0..self.jobs.jobs.len() {
            let cell = self.cells.get(node).and_then(|it| it.get());
            have.push(matches!(cell, Some(Some(_))));
        }
        have
    }
}
