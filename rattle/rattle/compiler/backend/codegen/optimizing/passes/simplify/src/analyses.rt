// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The analyses of the current function's graph, and helpers for walks over it.

pub mod climb;
pub mod marks;
pub mod spans;

ghost { from Rattle.mid.specs.Edges use Edged };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid_flow.specs.Ends use Ends };
ghost { from Rattle.mid_flow.specs.Flow use Linked };
ghost { from Rattle.mid_flow.specs.Nest use Nest };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.simplify.specs.Kept use Copied, Good };
ghost { from Rattle.simplify.specs.TheConstants use ssa-roles-PHIS as PHIS };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from Rattle.simplify.specs.Walk.Known use Ordered, k_of };
ghost { from Rattle.simplify.specs.Walk.Values use claim_of };

use crate::edit;
use crate::ssa::roles::PHIS;
use crate::values::known;
use crate::values::known::Known;
use ids::Label;
use mid::{BLOCKS, Func};
use mid_flow::dom::Dom;
use mid_flow::graph::Graph;
use mid_flow::live::Live;
use mid_flow::loops::Loops;
use mid_flow::same::same_edges;
use spans::Spans;

#[derive(Drop)]
pub struct Analyses {
    pub graph: Graph,
    pub dom: Dom,
    pub loops: Loops,
    /// Of a function with a loop.
    pub spans: Spans,
    pub live: Live,
    /// What is claimed of each phi, for a loop head to start from. The walk checks each input.
    pub claims: [Option<Known>; PHIS],
    /// The heads of loops that are claimed to write no memory. The walk checks each way back.
    pub still: [bool; BLOCKS],
}

impl Analyses {
    /// Recomputes everything except liveness.
    pub fn update(&mut self, f: &Func)
        requires { Sized f.now × Edged f.now }
        ensures { Analyzed self.new f.now × (self.new.live ≡ self.old.live) }
    {
        self.graph.fill(f);
        self.dom.fill(&self.graph);
        self.loops.clear(f.nblocks);
        self.loops.fill(&self.graph, &self.dom);
        self.loops.find_ends(&self.graph);
        if self.has_loop() {
            self.spans.fill(&self.graph);
        }
    }

    /// The next row of the order with a block of the loop, or else the loop's end or a later row.
    pub fn next_in(&self, head: Label, row: usize) -> usize
        requires {
            Linked self.now.graph
            × Nest self.now.loops self.now.graph
            × Ends self.now.loops self.now.graph
            × InOrder self.now.graph head.id
            × (row < self.now.graph.norder)
        }
        ensures { row < result }
    {
        let (g, mut next) = (&self.graph, row + 1);
        let end = self.loops.end(g, head);
        while next < end && !self.loops.contains(g, head, g.order[next]) {
            next = self.spans.past(next);
        }
        next
    }

    /// Replaces `f` by `new`. What was found of `f` stays if their graphs are the same.
    pub fn replace(&mut self, f: &mut Func, new: &Func)
        requires { Good f.old × Good new.now × Analyzed self.old f.old }
        ensures { Copied new.now f.new × Analyzed self.new f.new × (self.new.live ≡ self.old.live) }
    {
        let is_same = same_edges(f, new);
        edit::replace_with(f, new);
        if !is_same {
            self.update(f);
        }
    }

    pub fn claim(&self, nth: u32) -> Known
        requires { nth < PHIS }
        ensures { (result ≡ claim_of self.now nth) × Ordered (k_of result) }
    {
        let claim = self.claims[nth as usize];
        match claim {
            Some(k) => { if k.lo <= k.hi { k } else { known::ANY } }
            None => known::ANY,
        }
    }

    pub fn has_loop(&self) -> bool
        requires { Linked self.now.graph }
    {
        for i in 0..self.graph.norder {
            if self.loops.is_head[self.graph.order[i].id as usize] {
                return true;
            }
        }
        false
    }
}
