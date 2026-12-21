// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where rays meet blocks.

use crate::boxes::{Boxes, HALFWAY};
use crate::rays::{Landing, Meeting, Rays};
use crate::spans::Span;
use lanes::{Floats, Vectors};

ghost { from Rattle.fast.specs.Shapes use AllLand, AllMeet, Encloses, IsBlockOf };
ghost { from Rattle.fast.specs.Slabs use IsFace, IsSlab };

impl<level l> Boxes
where
    l >= 1,
    logic l
{
    #[inline(always)]
    pub fn meet(&self, rays: &Rays) -> Meeting
        ensures { AllMeet Encloses IsBlockOf self.now rays.now result }
    {
        let x = Boxes::slab(self.low.x, self.high.x, rays.from.x, rays.inverse.x);
        let y = Boxes::slab(self.low.y, self.high.y, rays.from.y, rays.inverse.y);
        let z = Boxes::slab(self.low.z, self.high.z, rays.from.z, rays.inverse.z);
        x.and(y.and(z)).before(rays.t)
    }

    #[inline(always)]
    fn slab(low: Floats, high: Floats, from: Floats, inverse: Floats) -> Span
        ensures { IsSlab low high from inverse result }
    {
        Span::between((low - from) * inverse, (high - from) * inverse)
    }

    /// A ray needn't recall which face it came in by. The spec lets it bounce off the nearest.
    #[inline(always)]
    pub fn land(&self, rays: &Rays) -> Landing
        ensures { AllLand IsBlockOf self.now rays.now result }
    {
        let stop = rays.from + rays.toward * rays.t;
        let x = Boxes::face(self.low.x, self.high.x, stop.x, rays.toward.x);
        let y = Boxes::face(self.low.y, self.high.y, stop.y, rays.toward.y);
        let z = Boxes::face(self.low.z, self.high.z, stop.z, rays.toward.z);
        let (on_x, on_y) = (
            y.height.max(z.height).below(x.height),
            z.height.below(y.height),
        );
        let normal = Vectors {
            x: x.normal.only(on_x),
            y: y.normal.only(!on_x & on_y),
            z: z.normal.only(!on_x & !on_y),
        };
        let height = x.height.max(y.height.max(z.height));
        Landing {
            point: stop + normal * (Floats::all(HALFWAY) - height),
            normal,
        }
    }

    #[inline(always)]
    fn face(low: Floats, high: Floats, stop: Floats, speed: Floats) -> Face
        ensures { IsFace low high stop speed result }
    {
        let rises = speed.is_positive();
        Face {
            normal: Floats::select(rises, Floats::all(-1.0), Floats::all(1.0)),
            height: Floats::select(rises, low - stop, stop - high),
        }
    }
}

/// The side of a slab that is turned to a ray, and how far above it the ray has stopped.
#[derive(Clone, Copy)]
pub struct Face {
    pub normal: Floats,
    pub height: Floats,
}
