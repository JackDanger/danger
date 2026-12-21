// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A second order of the blocks. What a loop's head needs comes to the loops within it against
//! their edges back, one loop for each round in postorder. In this order it comes to all of them
//! in one round: a block follows the blocks that it leads to, from the outermost head on.

ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS };

use crate::search::EDGES;
use ids::{Label, Run};
use wide_low::BLOCKS;

#[derive(Drop)]
pub struct Backward {
    /// The order that is not in use.
    pub order: [Label; BLOCKS],
    /// The edges into each block, as a chain of rows from 1 on.
    last: [u32; BLOCKS],
    from: [u32; EDGES],
    earlier: [u32; EDGES],
    seen: [bool; BLOCKS],
    path: [u32; BLOCKS],
    /// How many places at the start of `order` are still to fill.
    left: usize,
}

impl Backward {
    fn link(&mut self, edges: &[Run; BLOCKS], targets: &[Label; EDGES], nblocks: usize)
        requires { nblocks ≤ BLOCKS }
    {
        for b in 0..nblocks {
            self.last[b] = 0;
            self.seen[b] = false;
        }
        for b in 0..nblocks {
            for k in 0..edges[b].len {
                let row = (edges[b].first as usize + k as usize) % EDGES;
                let to = targets[row].id as usize % BLOCKS;
                self.from[row] = b as u32;
                self.earlier[row] = self.last[to];
                self.last[to] = row as u32 + 1;
            }
        }
    }

    /// Lists what leads to `root` and is not seen yet, each block before those that lead to it.
    fn ascend(&mut self, root: usize)
        requires { root < BLOCKS }
    {
        self.seen[root] = true;
        self.path[0] = root as u32;
        let mut depth = 1;
        let mut turns = EDGES + BLOCKS;
        while depth > 0 && turns > 0 {
            turns -= 1;
            let block = self.path[depth - 1];
            let row = self.last[block as usize % BLOCKS];
            if row == 0 {
                self.left = self.left.saturating_sub(1);
                self.order[self.left % BLOCKS] = Label { id: block };
                depth -= 1;
                continue;
            }
            let row = (row - 1) as usize % EDGES;
            self.last[block as usize % BLOCKS] = self.earlier[row];
            let from = self.from[row];
            if !self.seen[from as usize % BLOCKS] && depth < BLOCKS {
                self.seen[from as usize % BLOCKS] = true;
                self.path[depth] = from;
                depth += 1;
            }
        }
    }

    /// `postorder` lists each of the blocks once.
    pub fn find(
        &mut self,
        edges: &[Run; BLOCKS],
        targets: &[Label; EDGES],
        postorder: &[Label; BLOCKS],
        nblocks: usize,
    )
        requires { nblocks ≤ BLOCKS }
    {
        self.link(edges, targets, nblocks);
        self.left = nblocks;
        let mut k = nblocks;
        while k > 0 {
            k -= 1;
            let root = postorder[k].id as usize % BLOCKS;
            if !self.seen[root] {
                self.ascend(root);
            }
        }
    }
}
