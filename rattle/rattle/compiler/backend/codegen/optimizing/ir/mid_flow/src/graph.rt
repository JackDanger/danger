// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The reachable blocks in reverse postorder, and their predecessors.

ghost { from Rattle.mid.specs.Edges use Edged };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost {
  from Rattle.mid_flow.specs.Flow use
    Begins, Counted, Distinct, Flowing, Fresh, Grounded, Laid, Listed, Ordered, PredIn, Summed,
    Turned, Unlaid, Walked, len_at
};
ghost { from Rattle.mid_flow.specs.Listing use src_at };

use ids::{Label, Run};
use mid::{BLOCKS, Func, LISTS, Term};
use mid_func::regs::{edge, edges};

/// Two edges for each block and one for each case. `mid_func::shape::fits` bounds the cases.
pub const EDGES: usize = 2 * BLOCKS + LISTS;

#[derive(Drop)]
pub struct Graph {
    /// The reached blocks in reverse postorder.
    pub order: [Label; BLOCKS],
    pub norder: usize,
    pub reached: [bool; BLOCKS],
    /// The position in `order`, valid for reached blocks.
    pub rank: [u32; BLOCKS],
    /// A run of `sources`: one row for each edge into the block from a reached one.
    pub preds: [Run; BLOCKS],
    pub sources: [Label; EDGES],
    pub path: [Label; BLOCKS],
    /// For each block of `path`, how many of its edges are not tried yet.
    pub left: [u32; BLOCKS],
}

impl Graph {
    pub fn fill(&mut self, f: &Func)
        requires { Sized f.now × Edged f.now }
        ensures flowing { Flowing f.now self.new }
        ensures begins { Begins self.new f.now.nblocks }
    {
        for b in 0..f.nblocks {
            self.reached[b] = false;
            self.preds[b] = support::run::EMPTY;
        }
        self.postorder(f);
        self.reverse();
        self.lay_out_preds(f);
        self.list_preds(f);
    }

    /// The source of the nth edge into the block.
    pub fn pred(&self, block: Label, nth: u32) -> Label
        requires { PredIn self.now block.id nth }
        ensures { result.id ≡ src_at self.now.preds self.now.sources block.id nth }
    {
        self.sources[(self.preds[block.id as usize].first + nth) as usize]
    }

    pub fn npreds(&self, block: Label) -> u32
        requires { block.id < BLOCKS }
        ensures { result ≡ len_at self.now block.id }
    {
        self.preds[block.id as usize].len
    }

    /// Tries edges last to first, so that the first successor comes next in reverse postorder. Each
    /// edge is tried once, which counts it in its target's run.
    fn postorder(&mut self, f: &Func)
        requires { Sized f.now × Edged f.now × Fresh f.now self.old × Unlaid f.now self.old }
        ensures { Walked f.now self.new × Summed f.now self.new × Unlaid f.now self.new }
    {
        self.norder = 0;
        self.path[0] = Label { id: 0 };
        self.reached[0] = true;
        self.left[0] = edges(&f.blocks[0].term);
        let mut depth = 1;
        while depth > 0 {
            let b = self.path[depth - 1];
            let left = self.left[depth - 1];
            if left == 0 {
                self.order[self.norder] = b;
                self.norder += 1;
                depth -= 1;
                continue;
            }
            self.left[depth - 1] = left - 1;
            let to = edge(f, &f.blocks[b.id as usize].term, left - 1);
            self.preds[to.id as usize].len += 1;
            if !self.reached[to.id as usize] {
                self.reached[to.id as usize] = true;
                self.path[depth] = to;
                self.left[depth] = edges(&f.blocks[to.id as usize].term);
                depth += 1;
            }
        }
    }

    /// Turns postorder into reverse postorder, and gives each block its rank in it.
    fn reverse(&mut self)
        requires { Distinct self.old }
        ensures { Turned self.old self.new }
    {
        let n = self.norder;
        for i in 0..n / 2 {
            let b = self.order[i];
            self.order[i] = self.order[n - 1 - i];
            self.order[n - 1 - i] = b;
        }
        let mut i = 0;
        while i < n {
            self.rank[self.order[i].id as usize] = i as u32;
            i += 1;
        }
    }

    /// Gives each block an empty run with room for as many predecessors as its run counts.
    fn lay_out_preds(&mut self, f: &Func)
        requires {
            Sized f.now
            × Edged f.now
            × Ordered f.now self.old
            × Counted f.now self.old
            × Unlaid f.now self.old
        }
        ensures { Ordered f.now self.new × Laid f.now self.new × Grounded f.now self.new }
    {
        let mut first = 0;
        for i in 0..self.norder {
            let run = &mut self.preds[self.order[i].id as usize];
            run.first = first;
            first += run.len;
            run.len = 0;
        }
    }

    fn list_preds(&mut self, f: &Func)
        requires {
            Sized f.now
            × Edged f.now
            × Ordered f.now self.old
            × Laid f.now self.old
            × Grounded f.now self.old
        }
        ensures { Flowing f.now self.new × Grounded f.now self.new }
    {
        let i_end = self.norder;
        let mut i = 0;
        while i < i_end {
            let from = self.order[i];
            let term = &f.blocks[from.id as usize].term;
            match *term {
                Term::Jump { to } => self.list_pred(from, to),
                Term::Branch { yes, no, .. } => {
                    self.list_pred(from, yes);
                    self.list_pred(from, no);
                }
                _ => {
                    for k in 0..edges(term) {
                        self.list_pred(from, edge(f, term, k));
                    }
                }
            }
            i += 1;
        }
    }

    #[inline(always)]
    fn list_pred(&mut self, from: Label, to: Label)
        requires { PredIn self.old to.id (len_at self.old to.id) }
        ensures { Listed self.old self.new from to.id }
    {
        let run = self.preds[to.id as usize];
        self.sources[(run.first + run.len) as usize] = from;
        self.preds[to.id as usize].len += 1;
    }
}
