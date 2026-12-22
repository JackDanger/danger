// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Branches, and how they share the lanes of a node or a row.

use crate::balls::Balls;
use crate::boxes::Boxes;
use crate::plan::Item;
use crate::tree::{BALL, BLOCK, NOTHING, Plane};
use kernel::LANES;
use lanes::Vectors;
use optics::{Shape, Thing};

ghost {
  from Rattle.fast.specs.Growth use
    AreBalls, Fills, IsForest, IsHull, IsLeafOf, SeatsBalls, SeatsBoxes
};
ghost { from Rattle.kernel.specs.Steps use LANES };
ghost { from native.List use get_or };

/// A link that has no parent yet. Every lane has its box.
#[derive(Clone, Copy)]
pub struct Branch {
    pub bounds: Boxes,
    pub link: usize,
}

pub fn link(index: usize, kind: usize) -> usize
    requires { kind < 8 }
    ensures { result ≡ 8 * index + kind }
{
    // No memory holds this many things, but a slice's type doesn't say so.
    if index > usize::MAX / 8 {
        std::alloc::out_of_memory();
    }
    8 * index + kind
}

impl<level l> Branch
where
    l >= 1,
    logic l
{
    /// It is out of every ray's reach.
    pub fn nothing() -> Branch
        ensures { result.link ≡ 7 }
    {
        let nowhere = Vectors::all(99.0);
        Branch {
            bounds: Boxes {
                low: nowhere,
                high: nowhere,
            },
            link: NOTHING,
        }
    }

    pub fn leaves(things: &[Thing], items: &[Item]) -> Vec<Branch>
        ensures { (tree : _) → IsForest things.now tree items.now result }
        ensures few { length result ≤ length items.now }
    {
        let mut leaves = Vec::with_capacity(items.len());
        for i in 0..items.len() {
            if let Some(leaf) = Branch::leaf(things, items[i].number) {
                leaves.push(leaf);
            }
        }
        leaves
    }

    fn leaf(things: &[Thing], number: usize) -> Option<Branch>
        ensures { IsLeafOf things.now number result }
    {
        if things.len() <= number {
            return None;
        }
        let shape = things[number].shape;
        let Some(bounds) = Boxes::around(shape) else {
            return None
        };
        let kind = match shape {
            Shape::Ball { .. } => BALL,
            Shape::Block { .. } => BLOCK
        };
        Some(Branch {
            bounds,
            link: link(number, kind),
        })
    }

    pub fn are_balls(branches: &[Branch]) -> bool
        ensures { result ≡ true → AreBalls branches.now (length branches.now) }
    {
        for i in 0..branches.len() {
            if branches[i].link % 8 != BALL {
                return false;
            }
        }
        true
    }

    pub fn hull(branches: &[Branch]) -> Boxes
        ensures { IsHull branches.now (length branches.now) result }
    {
        let mut all = Boxes::empty();
        for i in 0..branches.len() {
            all = all.join(branches[i].bounds);
        }
        all
    }

    /// This one fills in for any that are missing.
    pub fn seat_boxes(&self, branches: &[Branch]) -> ([Plane; 6], [usize; LANES])
        ensures { SeatsBoxes self.now branches.now LANES result.0 result.1 }
    {
        let (mut boxes, mut links) = ([[0.0; LANES]; 6], [0; LANES]);
        for lane in 0..LANES {
            let it = self.or(branches, lane);
            let Boxes { low, high } = it.bounds;
            let (x, y, z) = (low.x.get(0), low.y.get(0), low.z.get(0));
            fill(
                &mut boxes,
                lane,
                [x, y, z, high.x.get(0), high.y.get(0), high.z.get(0)],
            );
            links[lane] = it.link;
        }
        (boxes, links)
    }

    pub fn seat_balls(&self, branches: &[Branch], start: usize) -> ([Plane; 4], [usize; LANES])
        requires { start < 32 }
        ensures { SeatsBalls self.now branches.now start LANES result.0 result.1 }
    {
        let (mut balls, mut numbers) = ([[0.0; LANES]; 4], [0; LANES]);
        for lane in 0..LANES {
            let it = self.or(branches, start + lane);
            let Balls {
                center: Vectors { x, y, z },
                reach,
            } = Balls::inside(&it.bounds);
            fill(
                &mut balls,
                lane,
                [x.get(0), y.get(0), z.get(0), reach.get(0)],
            );
            numbers[lane] = it.link / 8;
        }
        (balls, numbers)
    }

    #[inline(always)]
    fn or(&self, branches: &[Branch], at: usize) -> Branch
        ensures { result ≡ get_or branches.now at self.now }
    {
        if at < branches.len() {
            branches[at]
        } else {
            *self
        }
    }
}

#[inline(always)]
fn fill<const N: usize>(planes: &mut [Plane; N], lane: usize, values: [f32; N])
    requires { lane < LANES }
    ensures { Fills lane N values planes.old planes.new }
{
    for k in 0..N {
        planes[k][lane] = values[k];
    }
}
