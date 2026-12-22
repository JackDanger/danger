// Copyright 2009-2021 Intel Corporation
// SPDX-License-Identifier: Apache-2.0
// Modified by Anthropic, 2026-12-14

//! Where rays meet balls.

use crate::EPSILON;
use crate::boxes::{Boxes, HALFWAY};
use crate::rays::{Landing, Meeting, Rays};
use crate::spans::Span;
use lanes::{Floats, Vectors};

ghost {
  from Rattle.fast.specs.Balls use AllApproach, AllMeetBalls, AreBalls, AreInside, AreOutside
};
ghost { from Rattle.fast.specs.Shapes use AllLand, AllMeet, IsBallOf };

/// Rays stop this far short of halfway, so that even a ball with no radius has a clear normal.
const WIDER: f32 = EPSILON / 6.0;
/// If the square of half its chord is below this, a ray only grazes the skin. It counts as a miss,
/// since the normal might not face it.
const GRAZE: f32 = 0.3 * EPSILON * EPSILON;

#[derive(Clone, Copy)]
pub struct Balls {
    pub center: Vectors,
    pub reach: Floats,
}

impl<level l> Balls
where
    l >= 1,
    logic l
{
    #[inline(always)]
    pub fn inside(boxes: &Boxes) -> Balls
        ensures { AreInside boxes.now result }
    {
        let (center, halfway) = boxes.ball();
        let reach = halfway + Floats::all(WIDER);
        Balls { center, reach }
    }

    #[inline(always)]
    pub fn boxes(&self) -> Boxes
        ensures { AreOutside self.now result }
    {
        let reach = Vectors {
            x: self.reach,
            y: self.reach,
            z: self.reach,
        };
        Boxes {
            low: self.center - reach,
            high: self.center + reach,
        }
    }

    #[inline(always)]
    pub fn meet(&self, rays: &Rays) -> Meeting
        ensures { AllMeetBalls self.now rays.now result }
    {
        let (middle, square) = self.approach(rays);
        let is_deep = Floats::all(GRAZE).below(square);
        // Where a ray misses, this is a NaN.
        let half = square.sqrt();
        let Meeting { met, t } = Span {
            enter: middle - half,
            exit: middle + half,
        }
        .before(rays.t);
        Meeting {
            met: is_deep & met,
            t,
        }
    }

    /// When each ray is closest to the center, and the square of half its chord.
    #[inline(always)]
    fn approach(&self, rays: &Rays) -> (Floats, Floats)
        ensures { AllApproach self.now rays.now result.0 result.1 }
    {
        let Balls { center, reach } = *self;
        let ahead = center - rays.from;
        let middle = ahead.dot(rays.toward);
        let back = -middle;
        let closest = rays.toward.mul_add(back, ahead);
        let square = reach * reach - closest.dot(closest);
        (middle, square)
    }
}

impl<level l> Boxes
where
    l >= 1,
    logic l
{
    #[inline(always)]
    pub fn meet_ball(&self, rays: &Rays) -> Meeting
        ensures { AllMeet IsBallOf IsBallOf self.now rays.now result }
    {
        Balls::inside(self).meet(rays)
    }

    #[inline(always)]
    pub fn land_on_ball(&self, rays: &Rays) -> Landing
        ensures { AllLand IsBallOf self.now rays.now result }
    {
        let (center, halfway) = self.ball();
        let ahead = center - rays.from;
        let outward = rays.toward * rays.t - ahead;
        let normal = Rays::unit(outward);
        let point = center + normal * (halfway + Floats::all(HALFWAY));
        Landing { point, normal }
    }

    /// The center and the radius of the ball that fits in each box.
    #[inline(always)]
    fn ball(&self) -> (Vectors, Floats)
        ensures { AreBalls self.now result.0 result.1 }
    {
        let half = Floats::all(0.5);
        (
            (self.low + self.high) * half,
            (self.high.x - self.low.x) * half,
        )
    }
}
