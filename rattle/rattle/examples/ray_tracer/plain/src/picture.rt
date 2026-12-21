// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pixel is the mean of its paths.

use crate::Tracer;
use crate::dice::{THROWS, shifted};
use crate::numbers::{across, develop, fixed, on_sphere, point};
use crate::ray::Ray;
use crate::vector::{Vec3, ZERO};
use optics::{Color, Scene};

ghost { from Rattle.optics.specs.May use ◌∈◌ };
ghost { use Rattle.optics.specs.Picture as spec };
ghost { from Rattle.plain.specs.Lines use lines };
ghost { from Rattle.plain.specs.Refines use Shines, rolls, ε, ◌allows◌ };

const BOUNCES: usize = 4;

impl<level l> Tracer<'_>
where
    l >= 1,
    logic l
{
    pub(crate) fn pixel(self, at: u32) -> Color
        requires { at < self.scene.now.width * self.scene.now.height }
        ensures { result ∈ spec.pixel ε self.scene.now lines.throws at }
    {
        let (x, y) = (at % self.scene.width as u32, at / self.scene.width as u32);
        let mut total = ZERO;
        for throw in 0..THROWS {
            total = self.sample(x, y, &shifted(&self.scene.noise, at, throw)) + total;
        }
        let mean = total / THROWS as f64;
        Color {
            red: develop(mean.x),
            green: develop(mean.y),
            blue: develop(mean.z),
        }
    }

    fn sample(self, x: u32, y: u32, dice: &[u16; 16]) -> Vec3
        requires { x < self.scene.now.width × y < self.scene.now.height }
        ensures { spec.sample ε self.scene.now 4 x y (rolls dice.now) allows Shines 28 result }
    {
        let Scene {
            camera,
            sun,
            width,
            height,
            ..
        } = *self.scene;
        let right = point(camera.right) * across(x, dice[0], width);
        let down = point(camera.down) * across(y, dice[1], height);
        let sun = point(sun.center) + on_sphere(dice[2], dice[3]) * fixed(sun.radius);
        let ray = Ray::aim(point(camera.eye), point(camera.corner) + right + down);
        self.radiance(sun, BOUNCES, &dice[4..], ray)
    }
}
