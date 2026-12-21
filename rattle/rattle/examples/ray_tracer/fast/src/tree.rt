// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tree is four long arrays of numbers, which the kernel can put on huge pages.

use crate::balls::Balls;
use crate::boxes::Boxes;
use kernel::LANES;
use lanes::{Floats, Vectors};

ghost { from Rattle.fast.specs.Balls use orb };
ghost { from Rattle.fast.specs.Shapes use box };
ghost { from Rattle.fast.specs.Growth use AddsNode, AddsRow };
ghost {
  from Rattle.fast.specs.Trees use
    IsPart, balls_at, balls_of, boxes_at, boxes_of, link_at, number_at
};
ghost { from Rattle.kernel.specs.Steps use LANES, PARTS, plane };

/// A link is 8 times an index, plus a kind. This kind leads to a node that was made earlier.
pub const NODE: usize = 0;
/// Kinds from 1 to this lead to that many rows of balls.
pub const ROWS: usize = 4;
/// These two give the number of a thing, which fills the link's box.
pub const BLOCK: usize = 5;
pub const BALL: usize = 6;
pub const NOTHING: usize = 7;

/// One coordinate of every box in a node, or of every ball in a row.
pub type Plane = [f32; LANES];

/// A node has boxes and their links. A row has balls and their numbers.
#[derive(Drop)]
pub struct Tree {
    pub boxes: Vec<[Plane; 6]>,
    pub links: Vec<[usize; LANES]>,
    pub balls: Vec<[Plane; 4]>,
    pub numbers: Vec<[usize; LANES]>,
    /// A link to a node.
    pub root: usize,
}

impl Tree {
    #[inline(always)]
    pub fn boxes_at(&self, node: usize, part: usize) -> Boxes
        requires { node < length self.now.boxes × part < PARTS }
        ensures { IsPart part (box result) (box (boxes_at self.now node)) }
    {
        let it = &self.boxes[node];
        Boxes {
            low: Vectors {
                x: load(&it[0], part),
                y: load(&it[1], part),
                z: load(&it[2], part),
            },
            high: Vectors {
                x: load(&it[3], part),
                y: load(&it[4], part),
                z: load(&it[5], part),
            },
        }
    }

    /// One box in every lane.
    #[inline(always)]
    pub fn box_at(&self, node: usize, lane: usize) -> Boxes
        requires { node < length self.now.boxes × lane < LANES }
        ensures { (i : ℕ) → box result i ≡ box (boxes_at self.now node) lane }
    {
        let it = &self.boxes[node];
        Boxes {
            low: Vectors {
                x: pick(&it[0], lane),
                y: pick(&it[1], lane),
                z: pick(&it[2], lane),
            },
            high: Vectors {
                x: pick(&it[3], lane),
                y: pick(&it[4], lane),
                z: pick(&it[5], lane),
            },
        }
    }

    #[inline(always)]
    pub fn link_at(&self, node: usize, lane: usize) -> usize
        requires { node < length self.now.links × lane < LANES }
        ensures { result ≡ link_at self.now node lane }
    {
        self.links[node][lane]
    }

    #[inline(always)]
    pub fn balls_at(&self, row: usize, part: usize) -> Balls
        requires { row < length self.now.balls × part < PARTS }
        ensures { IsPart part (orb result) (orb (balls_at self.now row)) }
    {
        let it = &self.balls[row];
        Balls {
            center: Vectors {
                x: load(&it[0], part),
                y: load(&it[1], part),
                z: load(&it[2], part),
            },
            reach: load(&it[3], part),
        }
    }

    /// One ball in every lane.
    #[inline(always)]
    pub fn ball_at(&self, row: usize, lane: usize) -> Balls
        requires { row < length self.now.balls × lane < LANES }
        ensures { (i : ℕ) → orb result i ≡ orb (balls_at self.now row) lane }
    {
        let it = &self.balls[row];
        Balls {
            center: Vectors {
                x: pick(&it[0], lane),
                y: pick(&it[1], lane),
                z: pick(&it[2], lane),
            },
            reach: pick(&it[3], lane),
        }
    }

    #[inline(always)]
    pub fn number_at(&self, row: usize, lane: usize) -> usize
        requires { row < length self.now.numbers × lane < LANES }
        ensures { result ≡ number_at self.now row lane }
    {
        self.numbers[row][lane]
    }

    pub fn add_node(&mut self, boxes: [Plane; 6], links: [usize; LANES])
        ensures { AddsNode self.old self.new (boxes_of boxes) links }
    {
        self.boxes.push(boxes);
        self.links.push(links);
    }

    pub fn add_row(&mut self, balls: [Plane; 4], numbers: [usize; LANES])
        ensures { AddsRow self.old self.new (balls_of balls) numbers }
    {
        self.balls.push(balls);
        self.numbers.push(numbers);
    }
}

#[inline(always)]
fn load(it: &Plane, part: usize) -> Floats
    requires { part < PARTS }
    ensures { IsPart part result (plane it.now) }
{
    Floats::load(it, 8 * part)
}

#[inline(always)]
fn pick(it: &Plane, lane: usize) -> Floats
    requires { lane < LANES }
    ensures { result ≡ λ _. plane it.now lane }
{
    Floats::all(it[lane])
}
