// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The light that comes back along one path.

use crate::Tracer;
use crate::numbers::{color, die, fraction, on_sphere};
use crate::ray::{Hit, Ray};
use crate::vector::{Vec3, ZERO};
use optics::Thing;

ghost { use Rattle.optics.specs.Light as spec };
ghost {
  from Rattle.plain.specs.Refines use IsFirst, Shines, Lands, Tracks, rolls, ε, ◌allows◌, ◌∼◌
};

impl<level l> Tracer<'_>
where
    l >= 1,
    logic l
{
    pub(crate) fn radiance(self, sun: Vec3, bounces: usize, dice: &[u16], ray: Ray) -> Vec3
        requires { bounces ≤ 4 × 3 * bounces ≤ length dice.now }
        ensures {
            (s : _) (r : _) → sun ∼ s → Tracks ray r
            → spec.radiance ε self.scene.now s bounces (rolls dice.now) r
                allows Shines (7 * bounces) result
        }
    {
        if bounces == 0 {
            return ZERO;
        }
        let Some((thing, hit)) = self.first_hit(ray) else {
            return color(self.scene.sky)
        };
        if hit.t <= 0.0 {
            return ZERO;
        }
        let (left, later) = (bounces - 1, &dice[3..]);
        let light = if die(dice[2]) < fraction(thing.gloss) {
            let mirror = Ray::aim(hit.point, ray.toward.mirrored(hit.normal));
            self.radiance(sun, left, later, mirror)
        } else {
            let matte = Ray::aim(hit.point, hit.normal + on_sphere(dice[0], dice[1]));
            self.sunlight(sun, hit) + self.radiance(sun, left, later, matte)
        };
        color(thing.glow) + color(thing.color) * light
    }

    fn sunlight(self, sun: Vec3, hit: Hit) -> Vec3
        ensures {
            (s p n : _) → sun ∼ s → Lands hit p n
            → spec.sunlight ε self.scene.now s p n allows Shines 2 result
        }
    {
        let ray = Ray::aim(hit.point, sun);
        let None = self.first_hit(ray) else {
            return ZERO
        };
        color(self.scene.sun.color) * ray.toward.dot(hit.normal).max(0.0)
    }

    fn first_hit(self, ray: Ray) -> Option<(Thing, Hit)>
        ensures { (r : _) → Tracks ray r → IsFirst r self.scene.now.things result }
    {
        let mut first: Option<(Thing, Hit)> = None;
        for thing in &self.scene.things {
            match (ray.hit(thing.shape), first) {
                (None, _) => {}
                (Some(hit), Some((_, best))) if best.t <= hit.t => {}
                (Some(hit), _) => first = Some((*thing, hit)),
            }
        }
        first
    }
}
