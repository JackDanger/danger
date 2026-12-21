// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The steps of one bounce, for eight paths. A lane whose path has ended computes junk, and adds 0.

use crate::rays::{FAR, Landing, Rays};
use crate::surfaces::Surfaces;
use lanes::{Flags, Floats, Vectors};

ghost { from Rattle.fast.specs.Paths use IsBask, IsEscape, IsScatter, IsStrike, hits, sunny };

/// A path's color is `light`, plus `weight` times whatever it has yet to see.
#[derive(Clone, Copy)]
pub struct Paths {
    pub light: Vectors,
    pub weight: Vectors,
    pub normal: Vectors,
    pub matte: Flags,
}

impl<level l> Paths
where
    l >= 1,
    logic l
{
    /// Adds the sky's light to the paths that hit nothing, and says whether any path is left.
    /// Inlined, it would take its caller over the inliner's limit.
    #[inline(never)]
    pub fn escape(&mut self, rays: &Rays, sky: Vectors) -> bool
        ensures { IsEscape self.old self.new rays.now sky result }
    {
        self.light = self.light + self.weight * sky.only(rays.escaped());
        hits(rays).any()
    }

    #[inline(always)]
    pub fn strike(&mut self, rays: &mut Rays, surfaces: Surfaces, die: Floats)
        ensures { IsStrike self.old self.new rays.old rays.new surfaces die }
        ensures keeps { rays.new.thing ≡ rays.old.thing }
    {
        let hit = hits(rays);
        let Landing { point, normal } = surfaces.land(rays, hit);
        rays.start(point, hit);
        self.light = self.light + self.weight * surfaces.glow.only(hit);
        self.weight = self.weight * surfaces.color;
        self.normal = normal;
        self.matte = hit & surfaces.gloss.below(die);
    }

    /// A surface that faces away from the sun is dark whether or not it is shaded.
    #[inline(always)]
    pub fn sunny(&self, sun: &Rays) -> Flags
        ensures { result ≡ sunny self.now sun.now.toward }
    {
        self.matte & sun.toward.dot(self.normal).is_positive()
    }

    /// Adds sunlight to the paths whose ray to the sun got through.
    #[inline(always)]
    pub fn bask(&mut self, sun: &Rays, color: Vectors)
        ensures { IsBask self.old self.new sun.now color }
    {
        let cosine = sun.toward.dot(self.normal).only(sun.escaped());
        self.light = self.light + self.weight * (color * cosine);
    }

    #[inline(always)]
    pub fn scatter(&self, rays: &mut Rays, on_sphere: Vectors)
        ensures { IsScatter self.now rays.old rays.new on_sphere }
        ensures keeps { rays.new.thing ≡ rays.old.thing }
    {
        let normal = self.normal;
        let mirrored = rays.toward - normal * (Floats::all(2.0) * rays.toward.dot(normal));
        rays.aim(Vectors::select(self.matte, normal + on_sphere, mirrored));
    }
}

/// A ray that ends at 0 started inside something, and sees nothing.
#[inline(always)]
fn hits(rays: &Rays) -> Flags
    ensures { result ≡ hits rays.now }
{
    rays.t.is_positive() & rays.t.below(Floats::all(FAR))
}
