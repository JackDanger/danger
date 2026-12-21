// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes out the tree that a plan describes. The tree is right whatever the plan's steps say.

use crate::node::{Branch, link};
use crate::plan::{Item, Plan, Step};
use crate::tree::{NODE, ROWS, Tree};
use kernel::LANES;
use optics::Thing;

ghost { from Rattle.fast.specs.Growth use Adopts, AreBalls, AreBranches, Grows, MayGrow };
ghost { from Rattle.fast.specs.Trees use IsSound, IsTree };
ghost { from Rattle.kernel.specs.Steps use LANES };

#[derive(Clone, Copy)]
struct Builder<'a> {
    things: &'a [Thing],
    steps: &'a [Step],
}

impl<level l> Tree
where
    l >= 1,
    logic l
{
    pub fn new(things: &[Thing]) -> Tree
        ensures { IsTree things.now result }
        total_if { 100 < this-call.lock_limit }
    {
        let plan = Plan::new(things);
        let builder = Builder {
            things,
            steps: plan.steps.as_slice(),
        };
        let most = things.len() / 4;
        let (boxes, links) = (Vec::with_capacity(most), Vec::with_capacity(most));
        let (balls, numbers) = (Vec::with_capacity(most), Vec::with_capacity(most));
        let mut tree = Tree {
            boxes,
            links,
            balls,
            numbers,
            root: 0,
        };
        let top = builder.fit(&mut tree, plan.items.as_slice(), plan.steps.len(), LANES);
        tree.root = builder.adopt(&mut tree, top.as_slice()).link;
        tree
    }
}

impl<level l> Builder<'_>
where
    l >= 1,
    logic l
{
    /// Makes nodes and rows of the items, until there is room for what is left.
    /// Their step is the one before `end`.
    fn fit(self, tree: &mut Tree, items: &[Item], end: usize, room: usize) -> Vec<Branch>
        requires { IsSound self.things.now tree.old × 0 < room × room ≤ LANES }
        ensures { Grows self.things.now tree.old tree.new items.now result × length result ≤ room }
    {
        let at = end.saturating_sub(1);
        let (step, share) = self.step(at, room);
        if items.len()
            <= if share > 0 && step.lefts == 0 {
                room
            } else {
                1
            }
        {
            return Branch::leaves(self.things, items);
        }
        if room < if share == 0 { LANES } else { 2 } {
            if let Some(heap) = self.heap(tree, items, step.is_heap) {
                return vec![heap];
            }
            let below = self.fit(tree, items, end, LANES);
            let node = self.adopt(tree, below.as_slice());
            return vec![node];
        }
        let (left, right) = items.split_at(within(step.lefts, items.len()));
        let own = within(share, room);
        let mut first = self.fit(tree, left, at.saturating_sub(step.skip), own);
        let mut second = self.fit(tree, right, at, room - own);
        first.append(&mut second);
        first
    }

    /// A step, and how much of the room it gives to its left part.
    fn step(self, at: usize, room: usize) -> (Step, usize) {
        if self.steps.len() <= at {
            return (
                Step {
                    lefts: 0,
                    skip: 0,
                    shares: [0; LANES],
                    is_heap: false,
                },
                0,
            );
        }
        let step = self.steps[at];
        (
            step,
            step.shares[if 0 < room && room < LANES {
                room - 1
            } else {
                0
            }] as usize,
        )
    }

    fn adopt(self, tree: &mut Tree, branches: &[Branch]) -> Branch
        requires { AreBranches self.things.now tree.old branches.now × length branches.now ≤ LANES }
        ensures { Adopts self.things.now tree.old tree.new branches.now result }
        ensures kind { result.link % 8 ≡ 0 }
    {
        let link = link(tree.boxes.len(), NODE);
        let (boxes, links) = Branch::nothing().seat_boxes(branches);
        tree.add_node(boxes, links);
        Branch {
            bounds: Branch::hull(branches),
            link,
        }
    }

    fn heap(self, tree: &mut Tree, items: &[Item], wanted: bool) -> Option<Branch>
        requires { IsSound self.things.now tree.old }
        ensures { MayGrow self.things.now tree.old tree.new items.now result }
    {
        if !wanted || items.len() > 8 * ROWS {
            return None;
        }
        let leaves = Branch::leaves(self.things, items);
        let balls = leaves.as_slice();
        if balls.len() == 0 || !Branch::are_balls(balls) {
            return None;
        }
        Some(self.rows(tree, balls))
    }

    /// Spare lanes repeat the first ball.
    fn rows(self, tree: &mut Tree, balls: &[Branch]) -> Branch
        requires {
            AreBranches self.things.now tree.old balls.now × AreBalls balls.now (length balls.now)
            × (0 < length balls.now × length balls.now ≤ 32)
        }
        ensures { Adopts self.things.now tree.old tree.new balls.now result }
    {
        let (count, first) = ((balls.len() + LANES - 1) / LANES, balls[0]);
        let link = link(tree.balls.len(), count);
        for row in 0..count {
            let (planes, numbers) = first.seat_balls(balls, LANES * row);
            tree.add_row(planes, numbers);
        }
        Branch {
            bounds: Branch::hull(balls),
            link,
        }
    }
}

/// A place to part `count`, with something on each side.
fn within(wanted: usize, count: usize) -> usize
    requires { 2 ≤ count }
    ensures { 0 < result × result < count }
{
    if 0 < wanted && wanted < count {
        wanted
    } else {
        count / 2
    }
}
