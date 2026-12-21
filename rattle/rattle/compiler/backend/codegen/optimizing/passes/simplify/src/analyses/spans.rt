// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs of the order that a search through a loop may skip. A loop's last block may come after all
//! that its exits lead to.

ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid_flow.specs.Flow use Linked };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };

use ids::Label;
use mid::BLOCKS;
use mid_flow::graph::Graph;

#[derive(Drop)]
pub struct Spans {
    /// For each row, the last row before it with an edge to it.
    pub from: [u32; BLOCKS],
    /// For each row, how many of the next rows it leads to by edges among them.
    pub led: [u32; BLOCKS],
}

fn last_before(g: &Graph, b: Label, row: usize) -> u32
    requires { Linked g.now × InOrder g.now b.id }
{
    let mut last = 0;
    for k in 0..g.npreds(b) {
        let rank = g.rank[g.pred(b, k).id as usize];
        if last < rank && (rank as usize) < row {
            last = rank;
        }
    }
    last
}

impl Spans {
    /// The row after this one and those that it leads to. A block outside a loop leads to none of
    /// the loop's but by its head.
    pub fn past(&self, row: usize) -> usize
        requires { row < BLOCKS }
        ensures { row < result }
    {
        row + 1 + self.led[row] as usize
    }

    /// Each row is passed once, by the nearest that leads to it.
    pub fn fill(&mut self, g: &Graph)
        requires { Linked g.now }
    {
        let mut row = g.norder;
        while row > 0 {
            row -= 1;
            self.from[row] = last_before(g, g.order[row], row);
            let mut next = row + 1;
            while next < g.norder && self.from[next] as usize >= row {
                next = self.past(next).min(g.norder);
            }
            self.led[row] = (next - row - 1) as u32;
        }
    }
}
