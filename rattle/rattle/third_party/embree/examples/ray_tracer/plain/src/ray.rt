// Copyright 2009-2021 Intel Corporation
// SPDX-License-Identifier: Apache-2.0
// Modified by Anthropic, 2026-12-14

//! Where a ray meets a shape.

#![dialect(Rust)]

use crate::EPSILON;
use crate::numbers::{fixed, point};
use crate::vector::{Vec3, ZERO};
use optics::{Point, Shape};

ghost { use Rattle.optics.specs.Solids as spec };
ghost { from Rattle.optics.types use Ball, Block };
ghost {
  from Rattle.plain.specs.Refines use Cuts, IsAbout, IsAt, IsNonzero, IsNudged, IsSlab, Meets
};
ghost { from Rattle.plain.specs.Refines use IsSeen, Tracks, narrow, ε, ◌allows◌, ◌∼◌, ◌≈◌ };

/// A ray stops halfway through a shape's skin, and the next one starts from the skin's outside.
/// So rounding can neither let a ray through a shape, nor make it hit the one that it just left.
const HALFWAY: f64 = EPSILON / 2.0;
const TINY: f64 = EPSILON / 32.0;

#[derive(Clone, Copy)]
pub struct Ray {
    pub from: Vec3,
    pub toward: Vec3,
}

/// If `t` isn't positive, the ray started inside.
#[derive(Clone, Copy)]
pub struct Hit {
    pub t: f64,
    pub point: Vec3,
    pub normal: Vec3,
}

/// When a ray is between two opposite faces of a block, and the face that it enters by.
#[derive(Clone, Copy)]
pub struct Slab {
    pub enter: f64,
    pub exit: f64,
    pub face: f64,
    pub normal: f64,
}

impl<level l> Ray
where
    l >= 1,
    logic l
{
    /// The spec lets us aim a little off, which we spend on never dividing by zero.
    pub fn aim(from: Vec3, toward: Vec3) -> Ray
        ensures { (p v : _) → IsAt from p → toward ∼ v → spec.aim ε p v allows Tracks result }
        ensures sighted {
            (p v : _) → IsAt from p → IsSeen toward v → spec.aim narrow p v allows Tracks result
        }
    {
        let skew = Vec3 {
            x: nonzero(toward.x),
            y: nonzero(toward.y),
            z: nonzero(toward.z),
        };
        Ray {
            from,
            toward: skew.unit(),
        }
    }

    pub fn hit(self, shape: Shape) -> Option<Hit>
        ensures { (r : _) → Tracks self r → Meets r shape result }
    {
        match shape {
            Shape::Ball { center, radius } => self.hit_ball(center, radius),
            Shape::Block { low, high } => self.hit_block(low, high),
        }
    }

    fn hit_ball(self, center: Point, radius: i16) -> Option<Hit>
        ensures { (r : _) → Tracks self r → Meets r (Ball center radius) result }
    {
        let Some((t, exit)) = self.chord(center, radius) else {
            return None
        };
        if exit <= 0.0 {
            return None;
        }
        let normal = (self.from + self.toward * t - point(center)).unit();
        Some(Hit {
            t,
            point: point(center) + normal * (fixed(radius) + EPSILON),
            normal,
        })
    }

    /// When the ray enters and exits a ball. It may miss one that it only grazes.
    fn chord(self, center: Point, radius: i16) -> Option<(f64, f64)>
        ensures { (r : _) → Tracks self r → Cuts r center radius result }
    {
        let (center, reach) = (point(center), fixed(radius) + HALFWAY);
        if reach < 0.0 {
            return None;
        }
        let middle = (center - self.from).dot(self.toward);
        let closest = self.from + self.toward * middle - center;
        let square = reach * reach - closest.dot(closest);
        if square < TINY * TINY {
            None
        } else {
            let half = square.sqrt();
            Some((middle - half, middle + half))
        }
    }

    fn hit_block(self, low: Point, high: Point) -> Option<Hit>
        ensures { (r : _) → Tracks self r → Meets r (Block low high) result }
    {
        let x = Ray::slab(low.x, high.x, self.from.x, self.toward.x);
        let y = Ray::slab(low.y, high.y, self.from.y, self.toward.y);
        let z = Ray::slab(low.z, high.z, self.from.z, self.toward.z);
        let t = x.enter.max(y.enter.max(z.enter));
        let exit = x.exit.min(y.exit.min(z.exit));
        let stop = self.from + self.toward * t;
        if exit <= t.max(0.0) {
            None
        } else if t == x.enter {
            Some(Hit {
                t,
                point: Vec3 { x: x.face, ..stop },
                normal: Vec3 {
                    x: x.normal,
                    ..ZERO
                },
            })
        } else if t == y.enter {
            Some(Hit {
                t,
                point: Vec3 { y: y.face, ..stop },
                normal: Vec3 {
                    y: y.normal,
                    ..ZERO
                },
            })
        } else {
            Some(Hit {
                t,
                point: Vec3 { z: z.face, ..stop },
                normal: Vec3 {
                    z: z.normal,
                    ..ZERO
                },
            })
        }
    }

    fn slab(low: i16, high: i16, from: f64, speed: f64) -> Slab
        ensures {
            (f s : _) → IsAbout from f × speed ≈ s × IsNonzero s → IsSlab low high f s result
        }
    {
        let (low, high) = (fixed(low), fixed(high));
        let at_low = (low - HALFWAY - from) / speed;
        let at_high = (high + HALFWAY - from) / speed;
        if speed < 0.0 {
            Slab {
                enter: at_high,
                exit: at_low,
                face: high + EPSILON,
                normal: 1.0,
            }
        } else {
            Slab {
                enter: at_low,
                exit: at_high,
                face: low - EPSILON,
                normal: -1.0,
            }
        }
    }
}

fn nonzero(x: f64) -> f64
    ensures { IsNudged x result }
{
    if x.abs() < TINY { TINY } else { x }
}
