// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What one thread has seen of the earlier waves. It stays fixed while a batch is optimized.

ghost { from Rattle.mir_optimizer.specs.Waves.Jobs use Sees };

use crate::finished::Finished;
use crate::heuristics::NodeId;
use crate::waves::cells::Cells;
use std::mem::take;

#[derive(Drop)]
pub struct View<'c> {
    pub finished: Vec<Option<&'c Finished>>,
    /// Whether the node's cell has been read.
    is_read: Vec<bool>,
    /// Nodes to read with the next, which need no wait.
    pub ended: Vec<NodeId>,
}

impl<'c> View<'c> {
    pub fn new(cells: &Cells<'_, '_>) -> Self
        ensures { Sees cells.now.jobs.now result.finished }
    {
        let (mut finished, count) = (Vec::new(), cells.jobs.jobs.len());
        for _node in 0..count {
            finished.push(None);
        }
        View {
            finished,
            is_read: vec![false; count],
            ended: Vec::new(),
        }
    }

    /// Whether a node of this wave is to see that one, and doesn't yet.
    pub fn lacks(&self, node: NodeId, waves: &[u32], wave: u32) -> bool {
        let is_earlier = matches!(waves.get(node as usize), Some(own) if *own < wave);
        is_earlier && matches!(self.is_read.get(node as usize), Some(false))
    }

    /// Waits for those of earlier waves, and for what inlining them brings.
    #[partial]
    #[never_panics]
    pub fn see_all(&mut self, cells: &'c Cells<'_, '_>, nodes: &[NodeId], waves: &[u32], wave: u32)
        requires { Sees cells.now.jobs.now self.old.finished }
        ensures { Sees cells.now.jobs.now self.new.finished }
    {
        let mut brought = take(&mut self.ended);
        'nodes: for node in nodes {
            self.see(cells, *node, waves, wave, &mut brought);
        }
        let mut later = Vec::new();
        'brought: for node in brought.as_slice() {
            self.see(cells, *node, waves, wave, &mut later);
        }
    }

    /// Every batch has ended, so nothing is waited for.
    #[partial]
    #[never_panics]
    pub fn see_each(&mut self, cells: &'c Cells<'_, '_>, waves: &[u32])
        requires { Sees cells.now.jobs.now self.old.finished }
        ensures { Sees cells.now.jobs.now self.new.finished }
    {
        for node in 0..cells.jobs.plan.node_count() {
            self.see(cells, node, waves, u32::MAX, &mut Vec::new());
        }
    }

    #[partial]
    #[never_panics]
    fn see(
        &mut self,
        cells: &'c Cells<'_, '_>,
        node: NodeId,
        waves: &[u32],
        wave: u32,
        brought: &mut Vec<NodeId>,
    )
        requires { Sees cells.now.jobs.now self.old.finished }
        ensures { Sees cells.now.jobs.now self.new.finished }
    {
        let index = node as usize;
        if !matches!(waves.get(index), Some(own) if *own < wave) {
            return;
        }
        if index >= self.finished.len() || index >= self.is_read.len() {
            return;
        }
        self.is_read[index] = true;
        let Some((source, brings)) = cells.wait(node) else {
            return;
        };
        brought.extend_from_slice(brings);
        self.finished[index] = Some(source);
    }
}
