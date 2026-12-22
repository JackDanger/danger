// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A beam is a moving box that holds all of a pixel's rays. What it misses, they all miss.

use crate::PACKETS;
use crate::boxes::Boxes;
use crate::rays::{FAR, Rays};
use crate::spans::Span;
use lanes::{Flags, Floats, Set, Vectors};

ghost { from Rattle.fast.specs.Beams use Culls, IsBeamOf, IsHull, IsPast, IsWidened, edge };

/// No edge gets this far while a ray is in the scene.
const BEYOND: f32 = 2.0 * FAR;

/// On each axis, every ray stays between two edges.
#[derive(Clone, Copy)]
pub struct Beam {
    pub low: Edge,
    pub high: Edge,
}

/// The beam's low or high corner. At the time `gone`, which may be past, it is far below the scene
/// if it is the low one, and far above if it is the high one.
#[derive(Clone, Copy)]
pub struct Edge {
    pub from: Vectors,
    pub inverse: Vectors,
    pub gone: Vectors,
}

impl<level l> Beam
where
    l >= 1,
    logic l
{
    #[inline(never)]
    pub fn around(rays: &[Rays; PACKETS], packets: Set) -> Beam
        ensures { IsBeamOf rays.now packets result }
    {
        let (mut from, mut toward) = (Boxes::empty(), Boxes::empty());
        for k in packets {
            let live = rays[k].t.is_positive();
            from = from.widened(rays[k].from, live);
            toward = toward.widened(rays[k].toward, live);
        }
        let (from, toward) = (from.hull(), toward.hull());
        let low = Edge::new(from.low, toward.low, -BEYOND);
        Beam {
            low,
            high: Edge::new(from.high, toward.high, BEYOND),
        }
    }

    #[inline(always)]
    pub fn meet(&self, boxes: &Boxes) -> Flags
        ensures { Culls self.now boxes.now result }
    {
        let (above, below) = (self.high.past(boxes.low), self.low.past(boxes.high));
        above.and(below).before(Floats::all(FAR)).met
    }
}

impl<level l> Edge
where
    l >= 1,
    logic l
{
    #[inline(always)]
    fn new(from: Vectors, toward: Vectors, beyond: f32) -> Edge
        ensures { result ≡ edge from toward beyond }
    {
        Edge {
            from,
            inverse: Vectors::all(1.0) / toward,
            gone: Vectors::all(beyond) / toward,
        }
    }

    /// The times at which a high edge is above this corner, or a low edge is below it.
    #[inline(always)]
    fn past(&self, corner: Vectors) -> Span
        ensures { IsPast self.now corner result }
    {
        let t = (corner - self.from) * self.inverse;
        let x = Span::between(t.x, self.gone.x);
        let y = Span::between(t.y, self.gone.y);
        let z = Span::between(t.z, self.gone.z);
        x.and(y.and(z))
    }
}

impl Boxes {
    /// An idle lane becomes a NaN, which loses every comparison.
    #[inline(always)]
    fn widened(self, point: Vectors, live: Flags) -> Boxes
        ensures { IsWidened self point live result }
    {
        let point = Vectors::select(live, point, Vectors::all(f32::NAN));
        Boxes {
            low: point.min(self.low),
            high: point.max(self.high),
        }
    }

    #[inline(always)]
    fn hull(self) -> Boxes
        ensures { IsHull self result }
    {
        Boxes {
            low: self.low.least(),
            high: self.high.most(),
        }
    }
}
