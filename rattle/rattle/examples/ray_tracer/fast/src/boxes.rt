// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Eight boxes. Each stands for a block, for the ball that fits in it, or for a branch of the tree.

use crate::EPSILON;
use crate::numbers::{fixed, point};
use lanes::{Flags, Floats, Vectors};
use optics::Shape;

ghost { from Rattle.fast.specs.Beams use bound };
ghost { from Rattle.fast.specs.Refines use IsSpeed };
ghost { from Rattle.fast.specs.Shapes use IsAround, IsBox, Joins, box };
ghost { from std.Bool use cond };

/// A box reaches halfway through its shape's skin. That is all the margin that any test needs.
pub const HALFWAY: f32 = EPSILON / 2.0;

#[derive(Clone, Copy)]
pub struct Boxes {
    pub low: Vectors,
    pub high: Vectors,
}

impl<level l> Boxes
where
    l >= 1,
    logic l
{
    /// A shape that is inside out has no points, and needs no box.
    pub fn around(shape: Shape) -> Option<Boxes>
        ensures { IsAround shape result }
    {
        match shape {
            Shape::Ball { center, radius } => {
                if radius < 0 {
                    return None;
                }
                let reach = fixed(radius) + Floats::all(HALFWAY);
                let reach = Vectors {
                    x: reach,
                    y: reach,
                    z: reach,
                };
                let center = point(center);
                Some(Boxes {
                    low: center - reach,
                    high: center + reach,
                })
            }
            Shape::Block { low, high } => {
                if high.x < low.x || high.y < low.y || high.z < low.z {
                    return None;
                }
                let skin = Vectors::all(HALFWAY);
                Some(Boxes {
                    low: point(low) - skin,
                    high: point(high) + skin,
                })
            }
        }
    }

    #[inline(always)]
    pub fn empty() -> Boxes
        ensures { (i : ℕ) → IsBox (box result i) }
        ensures speeds { (side : _) (axis : _) (i : ℕ) → IsSpeed (bound result side axis i) }
    {
        Boxes {
            low: Vectors::all(2.0),
            high: Vectors::all(-2.0),
        }
    }

    #[inline(always)]
    pub fn join(self, other: Boxes) -> Boxes
        ensures { (i : ℕ) → Joins (box self i) (box other i) (box result i) }
    {
        Boxes {
            low: other.low.min(self.low),
            high: other.high.max(self.high),
        }
    }

    #[inline(always)]
    pub fn select(flags: Flags, a: Boxes, b: Boxes) -> Boxes
        ensures { (i : ℕ) → box result i ≡ cond (flags i) (box a i) (box b i) }
    {
        let low = Vectors::select(flags, a.low, b.low);
        Boxes {
            low,
            high: Vectors::select(flags, a.high, b.high),
        }
    }

    #[inline(always)]
    pub fn spread(&self, lane: usize) -> Boxes
        requires { lane < 8 }
        ensures { (i : ℕ) → box result i ≡ box self.now lane }
    {
        Boxes {
            low: self.low.spread(lane),
            high: self.high.spread(lane),
        }
    }

    /// The square of each box's distance from a point.
    #[inline(always)]
    pub fn gaps(&self, point: Vectors) -> Floats {
        let gap = (self.low - point)
            .max(point - self.high)
            .max(Vectors::all(0.0));
        gap.dot(gap)
    }
}
