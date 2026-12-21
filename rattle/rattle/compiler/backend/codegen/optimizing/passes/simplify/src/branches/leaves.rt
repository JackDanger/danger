// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A walk over a tree of tests of one register, to the blocks below it that test no further.

ghost { from Rattle.mid_flow.specs.Flow use Flowing };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.mid_flow.types use graph-Graph as Graph };
ghost { from Rattle.simplify.specs.Bounds.Copying use LeavesOn, OnGraph };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::walk::deciding::lookup::chain::{KEYS, tests_again};
use ids::Label;
use mid::{BLOCKS, Func};
use mid_flow::graph::Graph;
use mid_func::regs::{edge, edges};

/// A test, and how many of its edges are tried.
#[derive(Clone, Copy)]
struct Open {
    test: Label,
    tried: u32,
}

/// A test that is more than `KEYS` below the root counts as a leaf.
#[derive(Drop)]
pub struct Leaves {
    at: Open,
    above: [Open; KEYS],
    depth: usize,
}

impl Leaves {
    pub fn below(root: Label) -> Leaves
        ensures { (g : Graph) → InOrder g root.id → LeavesOn g result }
    {
        let at = Open {
            test: root,
            tried: 0,
        };
        Leaves {
            at,
            above: [at; KEYS],
            depth: 0,
        }
    }

    /// In the order of the edges.
    pub fn next(&mut self, f: &Func, g: &Graph) -> Option<Label>
        requires { Good f.now × Flowing f.now g.now × LeavesOn g.now self.old }
        ensures { LeavesOn g.now self.new × OnGraph g.now result }
    {
        // A test has one edge into it, so the walk enters it once and leaves it once.
        for counter in 0..2 * BLOCKS {
            let term = &f.blocks[self.at.test.id as usize].term;
            if self.at.tried >= edges(term) {
                if self.depth == 0 {
                    return None;
                }
                self.depth -= 1;
                self.at = self.above[self.depth];
                continue;
            }
            let to = edge(f, term, self.at.tried);
            self.at.tried += 1;
            if self.depth == KEYS || !tests_again(f, g, to) {
                return Some(to);
            }
            self.above[self.depth] = self.at;
            self.depth += 1;
            self.at = Open { test: to, tried: 0 };
        }
        None
    }
}
