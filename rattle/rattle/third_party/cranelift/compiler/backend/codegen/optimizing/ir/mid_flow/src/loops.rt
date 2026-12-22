// Modified by Anthropic, 2026-12-14

//! Natural loops and their nesting. Rows are valid for reached blocks, and for those cleared first.

ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid_flow.specs.Ends use Ends };
ghost { from Rattle.mid_flow.specs.Flow use Linked };
ghost { from Rattle.mid_flow.specs.Nest use Inner, Nest, parent_of };
ghost { from Rattle.mid_flow.specs.Tree use InOrder, Tree };
ghost { from Rattle.mid_flow.types use loops-Within as Within };

use crate::dom::Dom;
use crate::graph::{EDGES, Graph};
use ids::Label;
use mid::BLOCKS;

#[derive(Clone, Copy)]
pub enum Within {
    None,
    Loop { head: Label },
}

#[derive(Drop)]
pub struct Loops {
    pub is_head: [bool; BLOCKS],
    /// The innermost loop that contains the block, except the one that it heads.
    pub parent_loop: [Within; BLOCKS],
    /// The number of loops that contain the block, up to 255.
    pub depth: [u8; BLOCKS],
    pub work: [Label; EDGES],
    /// The last row of the order that holds the block or, for a head, a block of its loop.
    pub last: [u32; BLOCKS],
}

impl Loops {
    /// Puts the first `count` blocks in no loop, so that those which are not reached read so too.
    pub fn clear(&mut self, count: usize) {
        for b in 0..count.min(BLOCKS) {
            self.is_head[b] = false;
            self.parent_loop[b] = Within::None;
            self.depth[b] = 0;
        }
    }

    pub fn fill(&mut self, g: &Graph, d: &Dom)
        requires { Linked g.now × Tree d.now g.now }
        ensures { Nest self.new g.now }
    {
        for i in 0..g.norder {
            self.is_head[g.order[i].id as usize] = false;
            self.parent_loop[g.order[i].id as usize] = Within::None;
        }
        let mut i = g.norder;
        while i > 0 {
            i -= 1;
            self.collect_body(g, d, g.order[i]);
        }
        for i in 0..g.norder {
            let b = g.order[i].id as usize;
            let outer = match self.parent_loop[b] {
                Within::None => 0,
                Within::Loop { head } => self.depth[head.id as usize],
            };
            self.depth[b] = if self.is_head[b] && outer < 255 {
                outer + 1
            } else {
                outer
            };
        }
    }

    /// Finds what `end` gives. A loop's head comes before its blocks, so each loop is whole when it
    /// is added to the next.
    pub fn find_ends(&mut self, g: &Graph)
        requires { Linked g.now × Nest self.old g.now }
        ensures { Nest self.new g.now × Ends self.new g.now }
    {
        for i in 0..g.norder {
            self.last[g.order[i].id as usize] = i as u32;
        }
        let mut i = g.norder;
        while i > 0 {
            i -= 1;
            let b = g.order[i].id as usize;
            if let Within::Loop { head } = self.parent_loop[b] {
                let outer = head.id as usize;
                self.last[outer] = self.last[outer].max(self.last[b]);
            }
        }
    }

    /// The row of the order after the last block of the loop with this head.
    pub fn end(&self, g: &Graph, head: Label) -> usize
        requires { (head.id < BLOCKS) × Ends self.now g.now × InOrder g.now head.id }
        ensures { result ≤ g.now.norder }
    {
        self.last[head.id as usize] as usize + 1
    }

    /// The innermost loop that contains the block. A head is in its own loop.
    pub fn innermost(&self, block: Label) -> Within
        requires { block.id < BLOCKS }
        ensures { Inner self.now.parent_loop block result }
    {
        if self.is_head[block.id as usize] {
            Within::Loop { head: block }
        } else {
            self.parent_loop[block.id as usize]
        }
    }

    /// Whether the innermost loop around the block has this head.
    pub fn is_in(&self, head: Label, block: Label) -> bool
        requires { block.id < BLOCKS }
    {
        match self.innermost(block) {
            Within::None => false,
            Within::Loop { head: own } => own.id == head.id,
        }
    }

    pub fn contains(&self, g: &Graph, head: Label, block: Label) -> bool
        requires { Linked g.now × Nest self.now g.now × InOrder g.now block.id }
    {
        let mut b = block;
        while b.id != head.id {
            match self.parent_loop[b.id as usize] {
                Within::None => return false,
                Within::Loop { head: outer } => b = outer,
            }
        }
        true
    }

    /// Inner loops are collected first, and an outer loop takes each of them by its head. Skips a
    /// block whose rank is not above the head's: the head itself or, if the dominators are wrong, a
    /// block that would make a parent rank above its child.
    fn collect_body(&mut self, g: &Graph, d: &Dom, head: Label)
        requires { Linked g.now × Tree d.now g.now × Nest self.old g.now × InOrder g.now head.id }
        ensures { Nest self.new g.now }
    {
        let mut n = 0;
        let mut k = 0;
        while k < g.npreds(head) {
            let p = g.pred(head, k);
            if d.dominates(head, p) && n < EDGES {
                self.is_head[head.id as usize] = true;
                self.work[n] = p;
                n += 1;
            }
            k += 1;
        }
        while n > 0 {
            n -= 1;
            let b = self.outermost(g, self.work[n]);
            if g.rank[b.id as usize] <= g.rank[head.id as usize] {
                continue;
            }
            self.parent_loop[b.id as usize] = Within::Loop { head };
            k = 0;
            while k < g.npreds(b) && n < EDGES {
                self.work[n] = g.pred(b, k);
                n += 1;
                k += 1;
            }
        }
    }

    fn outermost(&self, g: &Graph, block: Label) -> Label
        requires { Linked g.now × Nest self.now g.now × InOrder g.now block.id }
        ensures {
            InOrder g.now result.id × (parent_of self.now.parent_loop result.id ≡ Within.None)
        }
    {
        let mut b = block;
        while let Within::Loop { head } = self.parent_loop[b.id as usize] {
            b = head;
        }
        b
    }
}
