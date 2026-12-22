// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a pixel's paths begin.

use crate::dice::{Dice, Die, Sphere};
use crate::numbers::{fixed, point};
use crate::paths::Paths;
use crate::rays::Rays;
use lanes::{Flags, Floats, Vectors};
use optics::{Point, Scene};

ghost { from Rattle.fast.specs.Views use IsRuler, IsOffset, IsView, Starts };

/// What all of a pixel's packets have in common.
#[derive(Clone, Copy)]
pub struct View<'a> {
    pub eye: Vectors,
    pub corner: Vectors,
    pub right: Ruler<'a>,
    pub down: Ruler<'a>,
    pub sun_center: Vectors,
    pub sun_radius: Floats,
    pub on_sun: Sphere<'a>,
}

/// An edge of the picture, and the pixel's place along it.
#[derive(Clone, Copy)]
pub struct Ruler<'a> {
    pub span: Vectors,
    pub pixel: Floats,
    pub pixels: Floats,
    pub die: Die<'a>,
}

impl<'a, level l> View<'a>
where
    l >= 1,
    logic l
{
    pub fn new(scene: &Scene, dice: &'a Dice, at: u32) -> View<'a>
        requires { at < scene.now.width * scene.now.height }
        ensures { IsView scene.now at result }
    {
        let Scene {
            camera,
            sun,
            width,
            height,
            ..
        } = *scene;
        let noise = scene.noise.as_slice();
        View {
            eye: point(camera.eye),
            corner: point(camera.corner),
            right: Ruler::new(
                camera.right,
                at % width as u32,
                width,
                dice.die(noise, at, 0),
            ),
            down: Ruler::new(
                camera.down,
                at / width as u32,
                height,
                dice.die(noise, at, 1),
            ),
            sun_center: point(sun.center),
            sun_radius: fixed(sun.radius),
            on_sun: dice.sphere(noise, at, 2),
        }
    }

    /// A path looks for the sun in the same direction from every bounce, so it aims only once.
    #[inline(always)]
    pub fn start(&self, packet: usize, paths: &mut Paths, rays: &mut Rays, sun: &mut Rays)
        requires { packet < 32 }
        ensures { Starts self.now packet paths.new rays.new sun.new }
        ensures keeps { rays.new.thing ≡ rays.old.thing }
    {
        paths.light = Vectors::all(0.0);
        paths.weight = Vectors::all(1.0);
        rays.aim(self.corner + self.right.offset(packet) + self.down.offset(packet));
        rays.start(self.eye, Flags::all(true));
        sun.aim(self.sun_center + self.on_sun.roll(packet) * self.sun_radius);
    }
}

impl<'a> Ruler<'a> {
    fn new(span: Point, pixel: u32, pixels: u16, die: Die<'a>) -> Ruler<'a>
        requires { pixel < pixels }
        ensures { IsRuler span pixel pixels result × (result.die ≡ die) }
    {
        let (pixel, pixels) = (Floats::all(pixel as f32), Floats::all(pixels as f32));
        Ruler {
            span: point(span),
            pixel,
            pixels,
            die,
        }
    }

    #[inline(always)]
    fn offset(&self, packet: usize) -> Vectors
        requires { packet < 32 }
        ensures { IsOffset self.now packet result }
    {
        self.span * ((self.pixel + self.die.roll(packet)) / self.pixels)
    }
}
