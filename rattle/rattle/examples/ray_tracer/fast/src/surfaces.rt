// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a path needs to know of the thing that it meets.

use crate::boxes::Boxes;
use crate::numbers::color;
use crate::rays::{Landing, Rays};
use lanes::{Flags, Floats, Indices, Vectors};
use optics::{Shape, Thing};

ghost { from Rattle.fast.specs.Refines use ◌≈◌ };
ghost {
  from Rattle.fast.specs.Surfaces use
    AreSurfaces, Depicts, HasRows, IsTableOf, LandOn, Packs, Unpacks, surface, threshold
};

#[derive(Clone, Copy)]
pub struct Surfaces {
    pub bounds: Boxes,
    /// Positive for a ball.
    pub round: Floats,
    pub gloss: Floats,
    pub color: Vectors,
    pub glow: Vectors,
}

/// Each thing's surface, packed into two rows of eight floats.
#[derive(Drop)]
pub struct Table {
    pub shapes: Vec<Floats>,
    pub paints: Vec<Floats>,
}

impl<level l> Surfaces
where
    l >= 1,
    logic l
{
    fn of(thing: Thing) -> Surfaces
        ensures { Depicts (surface result 0) thing }
    {
        Surfaces {
            bounds: Boxes::around(thing.shape).unwrap_or(Boxes::empty()),
            round: Floats::all(if let Shape::Ball { .. } = thing.shape {
                1.0
            } else {
                0.0
            }),
            gloss: threshold(thing.gloss),
            color: color(thing.color),
            glow: color(thing.glow),
        }
    }

    #[inline(always)]
    pub fn land(&self, rays: &Rays, hit: Flags) -> Landing
        ensures { LandOn self.now rays.now hit result.point result.normal }
    {
        let flat = self.bounds.land(rays);
        let round = hit & self.round.is_positive();
        if !round.any() {
            return flat;
        }
        let curved = self.bounds.land_on_ball(rays);
        let point = Vectors::select(round, curved.point, flat.point);
        let normal = Vectors::select(round, curved.normal, flat.normal);
        Landing { point, normal }
    }
}

impl<level l> Table
where
    l >= 1,
    logic l
{
    pub fn new(things: &[Thing]) -> Table
        ensures { IsTableOf things.now result }
    {
        // A list that grows bit by bit would get few huge pages.
        let (count, zero) = (things.len().saturating_add(1), Floats::all(0.0));
        let (mut shapes, mut paints) = (Vec::with_capacity(count), Vec::with_capacity(count));
        for number in 0..things.len() {
            let it = Surfaces::of(things[number]);
            shapes.push(pack(it.bounds.low, it.bounds.high, it.round, it.gloss));
            paints.push(pack(it.color, it.glow, zero, zero));
        }
        // Idle lanes read a row too, so even an empty scene has one.
        shapes.push(zero);
        paints.push(zero);
        Table { shapes, paints }
    }

    #[inline(always)]
    pub fn get(&self, numbers: &Indices) -> Surfaces
        requires { HasRows self.now numbers.now }
        ensures { (all : _) → IsTableOf all self.now → AreSurfaces all numbers.now result }
    {
        let (low, high, round, gloss) = unpack(numbers.gather(&self.shapes));
        let (color, glow, _, _) = unpack(numbers.gather(&self.paints));
        Surfaces {
            bounds: Boxes { low, high },
            round,
            gloss,
            color,
            glow,
        }
    }
}

/// `gloss / 255`, moved to midway between two values of a die, so that comparing them is exact.
fn threshold(gloss: u8) -> Floats
    ensures { result 0 ≈ threshold gloss }
{
    let faces = (65536 * gloss as u32 + 127) / 255;
    Floats::all(faces as f32) / Floats::all(65536.0)
}

fn pack(u: Vectors, v: Vectors, a: Floats, b: Floats) -> Floats
    ensures { Packs (u, v, a, b) result }
{
    Floats::from_array([
        u.x.get(0),
        u.y.get(0),
        u.z.get(0),
        v.x.get(0),
        v.y.get(0),
        v.z.get(0),
        a.get(0),
        b.get(0),
    ])
}

#[inline(always)]
fn unpack(columns: [Floats; 8]) -> (Vectors, Vectors, Floats, Floats)
    ensures { Unpacks columns result }
{
    let [ux, uy, uz, vx, vy, vz, a, b] = columns;
    (
        Vectors {
            x: ux,
            y: uy,
            z: uz,
        },
        Vectors {
            x: vx,
            y: vy,
            z: vz,
        },
        a,
        b,
    )
}
