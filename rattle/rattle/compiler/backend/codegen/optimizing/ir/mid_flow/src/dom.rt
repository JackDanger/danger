// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The dominator tree, by Cooper, Harvey and Kennedy's iteration. Rows are valid for reached
//! blocks.

ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid_flow.specs.Flow use Linked, rank_at };
ghost { from Rattle.mid_flow.specs.Tree use Forest, InOrder, Meets, Row, SingleTo, Tree };
ghost { from native.List use get_or };

use crate::graph::Graph;
use ids::Label;
use mid::BLOCKS;

#[derive(Drop)]
pub struct Dom {
    /// The immediate dominator. The entry's is itself.
    pub idom: [Label; BLOCKS],
    /// The depth in the tree.
    pub depth: [u32; BLOCKS],
    /// The reached blocks in preorder, with children in reverse postorder, so that a block follows
    /// the sources of its forward edges. It is as long as the graph's order.
    pub preorder: [Label; BLOCKS],
    /// A block's subtree is the `size` rows of `preorder` from `first` on.
    pub first: [u32; BLOCKS],
    pub size: [u32; BLOCKS],
    /// How many rows of the block's subtree are given out so far.
    pub placed: [u32; BLOCKS],
    /// Whether an edge into the block comes from it or from a later one.
    pub returns: [bool; BLOCKS],
}

/// A block with more ways in marks the rows that it climbs.
const MANY: u32 = 16;

impl Dom {
    pub fn fill(&mut self, g: &Graph)
        requires { Linked g.now }
        ensures { Tree self.new g.now }
    {
        self.idom[0] = Label { id: 0 };
        self.clear_marks(g);
        for i in 1..g.norder {
            self.begin(g, i);
        }
        self.settle(g);
        self.number(g);
    }

    /// The bound makes the loop end, and no graph should need so many passes. A tree cut short may
    /// be wrong, and the passes whose output depends on it check that output.
    fn settle(&mut self, g: &Graph)
        requires {
            Linked g.now
            × Forest self.old.idom g.now g.now.norder
            × SingleTo self.old.idom g.now g.now.norder
        }
        ensures {
            Forest self.new.idom g.now g.now.norder × SingleTo self.new.idom g.now g.now.norder
        }
    {
        if self.is_settled(g) {
            return;
        }
        let mut passes = 0;
        while passes < g.norder + 3 && self.improve(g) {
            passes += 1;
        }
    }

    /// Whether another pass would change nothing. In the first pass a block has seen the candidates
    /// of all its predecessors but those from which an edge comes back, so only their targets are
    /// tried.
    fn is_settled(&mut self, g: &Graph) -> bool
        requires { Linked g.now × Forest self.old.idom g.now g.now.norder }
        ensures { self.new.idom ≡ self.old.idom }
    {
        for i in 1..g.norder {
            let b = g.order[i];
            if self.returns[b.id as usize]
                && !self.comes_round(g, b)
                && self.meet_of_preds(g, b).id != self.idom[b.id as usize].id
            {
                return false;
            }
        }
        true
    }

    /// Whether each edge that comes back comes from below the block, and so leaves its candidate as
    /// it is. The rows that it marks come later than `b`, and those that `begin` marked alike earlier.
    fn comes_round(&mut self, g: &Graph, b: Label) -> bool
        requires { Linked g.now × Forest self.old.idom g.now g.now.norder × InOrder g.now b.id }
        ensures { self.new.idom ≡ self.old.idom }
    {
        let (rank, count) = (g.rank[b.id as usize], g.npreds(b));
        if count <= MANY {
            return false;
        }
        for k in 0..count {
            let p = g.pred(b, k);
            if g.rank[p.id as usize] > rank
                && !climbs_to_mark(&self.idom, &mut self.placed, g, b, p, rank, g.norder)
                && self.intersect(g, b, p).id != b.id
            {
                return false;
            }
        }
        true
    }

    /// A block dominates itself.
    pub fn dominates(&self, above: Label, below: Label) -> bool
        requires {
            (above.id < BLOCKS)
            × (below.id < BLOCKS)
            × (get_or self.now.first above.id 0 + get_or self.now.size above.id 0 < 2 ^ 32)
        }
        ensures {
            result ≡ true
            → (get_or self.now.first above.id 0 ≤ get_or self.now.first below.id 0)
              × (get_or self.now.first below.id 0
                  < get_or self.now.first above.id 0 + get_or self.now.size above.id 0)
        }
    {
        let first = self.first[above.id as usize];
        let at = self.first[below.id as usize];
        first <= at && at < first + self.size[above.id as usize]
    }

    fn improve(&mut self, g: &Graph) -> bool
        requires { Linked g.now × Forest self.old.idom g.now g.now.norder }
        ensures {
            Forest self.new.idom g.now g.now.norder × SingleTo self.new.idom g.now g.now.norder
        }
    {
        let mut changed = false;
        for i in 1..g.norder {
            let b = g.order[i];
            let parent = self.meet_of_preds(g, b);
            if self.idom[b.id as usize].id != parent.id {
                self.idom[b.id as usize] = parent;
                changed = true;
            }
        }
        changed
    }

    /// Some predecessor comes earlier in reverse postorder. The last come first, so that a chain
    /// of tests with one target is climbed once.
    fn meet_of_preds(&self, g: &Graph, b: Label) -> Label
        requires {
            Linked g.now
            × Forest self.now.idom g.now g.now.norder
            × InOrder g.now b.id
            × (0 < rank_at g.now b.id)
        }
        ensures { Meets g.now b.id result.id }
    {
        let count = g.npreds(b);
        let mut meet = g.pred(b, count - 1);
        for k in 1..count {
            meet = self.intersect(g, meet, g.pred(b, count - 1 - k));
        }
        meet
    }

    /// Gives the nth block in the order a candidate for `idom`, from the predecessors before it.
    fn begin(&mut self, g: &Graph, nth: usize)
        requires {
            Linked g.now
            × Forest self.old.idom g.now nth
            × SingleTo self.old.idom g.now nth
            × (0 < nth)
            × (nth < g.now.norder)
        }
        ensures { Forest self.new.idom g.now (nth + 1) × SingleTo self.new.idom g.now (nth + 1) }
    {
        let b = g.order[nth];
        // The block itself stands for no candidate yet.
        let mut meet = b;
        let mut returns = false;
        let count = g.npreds(b);
        for k in 0..count {
            let p = g.pred(b, count - 1 - k);
            if g.rank[p.id as usize] as usize >= nth {
                returns = true;
            } else if meet.id == b.id {
                meet = p;
            } else if count <= MANY
                || !climbs_to_mark(&self.idom, &mut self.placed, g, meet, p, nth as u32, nth)
            {
                meet = self.intersect(g, meet, p);
            }
        }
        self.idom[b.id as usize] = meet;
        self.returns[b.id as usize] = returns;
    }

    /// `placed` holds the marks until the tree is numbered.
    fn clear_marks(&mut self, g: &Graph)
        requires { Linked g.now }
        ensures { self.new.idom ≡ self.old.idom }
    {
        for i in 0..g.norder {
            self.placed[g.order[i].id as usize] = 0;
        }
    }

    fn intersect(&self, g: &Graph, a: Label, b: Label) -> Label
        requires {
            (n : ℕ) × Linked g.now
            × (n ≤ g.now.norder)
            × Forest self.now.idom g.now n
            × Row g.now n a.id
            × Row g.now n b.id
        }
        ensures {
            InOrder g.now result.id
            × (rank_at g.now result.id ≤ rank_at g.now a.id)
            × (rank_at g.now result.id ≤ rank_at g.now b.id)
        }
    {
        let mut x = a;
        let mut y = b;
        while x.id != y.id {
            if g.rank[x.id as usize] > g.rank[y.id as usize] {
                x = self.idom[x.id as usize];
            } else {
                y = self.idom[y.id as usize];
            }
        }
        x
    }

    /// Sizes each subtree from the leaves up, and then lays the subtrees out from the root down.
    fn number(&mut self, g: &Graph)
        requires {
            Linked g.now
            × Forest self.old.idom g.now g.now.norder
            × SingleTo self.old.idom g.now g.now.norder
        }
        ensures { Tree self.new g.now }
    {
        for i in 0..g.norder {
            self.size[g.order[i].id as usize] = 1;
            self.preorder[i] = g.order[i];
        }
        let mut i = g.norder;
        while i > 1 {
            i -= 1;
            let b = g.order[i].id as usize;
            self.size[self.idom[b].id as usize] += self.size[b];
        }
        self.first[0] = 0;
        self.placed[0] = 1;
        self.depth[0] = 0;
        self.preorder[0] = Label { id: 0 };
        for i in 1..g.norder {
            let b = g.order[i].id as usize;
            let parent = self.idom[b].id as usize;
            self.first[b] = self.first[parent] + self.placed[parent];
            self.placed[parent] += self.size[b];
            self.placed[b] = 1;
            self.depth[b] = self.depth[parent] + 1;
            self.preorder[self.first[b] as usize] = g.order[i];
        }
    }
}

/// Whether the way up from `p` meets one that was climbed with the same mark before. It then lies
/// below `meet`, so that each row is climbed once, in whatever order the predecessors come.
fn climbs_to_mark(
    idom: &[Label; BLOCKS],
    marks: &mut [u32; BLOCKS],
    g: &Graph,
    meet: Label,
    p: Label,
    mark: u32,
    _rows: usize,
) -> bool
    requires {
        Linked g.now
        × (_rows ≤ g.now.norder)
        × Forest idom.now g.now _rows
        × Row g.now _rows meet.id
        × Row g.now _rows p.id
    }
{
    let mut x = p;
    while g.rank[x.id as usize] > g.rank[meet.id as usize] {
        if marks[x.id as usize] == mark {
            return true;
        }
        marks[x.id as usize] = mark;
        x = idom[x.id as usize];
    }
    false
}
