// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! All of a pixel's paths take each step together. A packet drops out once its eight have ended.

use crate::PACKETS;
use crate::camera::View;
use crate::crowd::{Bundle, Crowd};
use crate::mean::mean;
use crate::paths::Paths;
use crate::rays::{Rays, Wanted};
use crate::walker::Guide;
use crate::world::World;
use lanes::{Flags, Indices, Set, Vectors};
use optics::{Color, Scene};

ghost { from Rattle.fast.specs.Casts use IsCastIn };
ghost { from Rattle.fast.specs.Net use net };
ghost { from Rattle.fast.specs.Pixels use AllFly, AllLinger, IsReady, IsWorld, Lends };
ghost { from Rattle.fast.specs.Refines use ε };
ghost { from Rattle.optics.specs.May use ◌∈◌ };
ghost { use Rattle.optics.specs.Picture as spec };

const BOUNCES: usize = 4;

/// Working space for one pixel at a time.
#[derive(Clone, Copy)]
pub struct Pixel {
    pub paths: [Paths; PACKETS],
    pub rays: [Rays; PACKETS],
    pub suns: [Rays; PACKETS],
    pub crowd: Crowd,
}

#[derive(Clone, Copy)]
pub struct Tracer<'a> {
    pub scene: &'a Scene,
    pub world: &'a World,
    pub at: u32,
}

impl<level l> Pixel
where
    l >= 1,
    logic l
{
    pub fn new() -> Pixel {
        let (zero, thing) = (Vectors::all(0.0), Indices::all(0));
        let paths = Paths {
            light: zero,
            weight: zero,
            normal: zero,
            matte: Flags::all(false),
        };
        let rays = Rays {
            from: zero,
            toward: zero,
            inverse: zero,
            t: zero.x,
            thing,
        };
        let crowd = Crowd::new();
        Pixel {
            paths: [paths; PACKETS],
            rays: [rays; PACKETS],
            suns: [rays; PACKETS],
            crowd,
        }
    }

    pub fn render(&mut self, scene: &Scene, world: &World, at: u32) -> Color
        requires { IsWorld scene.now world.now × at < scene.now.width * scene.now.height }
        ensures { ∥ result ∈ spec.pixel ε scene.now net.throws at ∥₁ }
    {
        let tracer = Tracer { scene, world, at };
        let mut live = tracer.start(self);
        for bounce in 0..BOUNCES {
            let (landed, sunny) = tracer.arrive(bounce, live, self);
            tracer.leave(bounce, landed, sunny, self);
            live = landed;
        }
        mean(&self.paths)
    }

    #[inline(always)]
    fn packet(&mut self, k: usize) -> (&mut Paths, &mut Rays, &mut Rays)
        requires { k < 32 }
        ensures { Lends self.old self.new k result }
    {
        (&mut self.paths[k], &mut self.rays[k], &mut self.suns[k])
    }
}

impl<level l> Tracer<'_>
where
    l >= 1,
    logic l
{
    /// This uses four dice, and each bounce the next three.
    fn start(self, pixel: &mut Pixel) -> Set
        requires { IsReady self }
        ensures { AllFly self 0 result pixel.new }
    {
        let view = View::new(self.scene, &self.world.dice, self.at);
        let all = Set::all();
        for k in all {
            let (paths, rays, sun) = pixel.packet(k);
            rays.thing = Indices::all(0);
            view.start(k, paths, rays, sun);
        }
        all
    }

    /// Gives the packets in which some path has landed, and those of them that may see the sun.
    fn arrive(self, bounce: usize, live: Set, pixel: &mut Pixel) -> (Set, Set)
        requires { IsReady self × bounce < 4 × AllFly self bounce live pixel.old }
        ensures { AllLinger self bounce result.0 result.1 pixel.new }
    {
        self.cast(
            bounce,
            &mut pixel.crowd,
            &mut pixel.rays,
            live,
            Wanted::First,
        );
        let die = self
            .world
            .dice
            .die(&self.scene.noise, self.at, 4 + 3 * bounce + 2);
        let (mut landed, mut sunny) = (Set::none(), Set::none());
        for k in live {
            let (paths, rays, sun) = pixel.packet(k);
            if paths.escape(rays, self.world.sky) {
                let surfaces = self.world.surfaces.get(&rays.thing);
                paths.strike(rays, surfaces, die.roll(k));
                let wanted = paths.sunny(sun);
                sun.start(rays.from, wanted);
                landed.insert_if(true, k);
                sunny.insert_if(wanted.any(), k);
            }
        }
        (landed, sunny)
    }

    /// Casts the rays to the sun, adds its light, and aims the next bounce.
    #[inline(always)]
    fn cast(self, bounce: usize, crowd: &mut Crowd, rays: &mut Bundle, packets: Set, wanted: Wanted)
        requires { IsReady self }
        ensures { IsCastIn self.scene.now.things wanted packets rays.old rays.new }
    {
        let guide = Guide {
            tree: &self.world.tree,
            things: self.scene.things.as_slice(),
            wanted,
        };
        crowd.cast(guide, bounce, rays, packets);
    }

    fn leave(self, bounce: usize, landed: Set, sunny: Set, pixel: &mut Pixel)
        requires { IsReady self × bounce < 4 × AllLinger self bounce landed sunny pixel.old }
        ensures { AllFly self (bounce + 1) landed pixel.new }
    {
        self.cast(
            bounce,
            &mut pixel.crowd,
            &mut pixel.suns,
            sunny,
            Wanted::Any,
        );
        let sphere = self
            .world
            .dice
            .sphere(&self.scene.noise, self.at, 4 + 3 * bounce);
        for k in landed {
            let (paths, rays, sun) = pixel.packet(k);
            paths.bask(sun, self.world.sun);
            if bounce + 1 < BOUNCES {
                paths.scatter(rays, sphere.roll(k));
            }
        }
    }
}
