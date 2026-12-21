// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A fast path tracer. A pixel's 256 paths travel together, as 32 packets of eight SIMD lanes.
//!
//! Start at `pixel`, which is the main loop, and `paths`, which is one bounce. `cast` finds what
//! rays hit, in the boxes that `tree` builds. A distance along a ray is called a time.
//!
//! Only the contract of `render` has to be read. The others are lemmas on the way to it.

#![total]

mod balls;
mod beam;
mod blocks;
mod boxes;
mod builder;
mod camera;
mod cast;
mod crowd;
mod cuts;
mod dice;
mod lone;
mod mean;
mod net;
mod node;
mod numbers;
mod paths;
mod pixel;
mod plan;
mod prices;
mod rays;
mod spans;
mod surfaces;
mod threads;
mod tree;
mod walker;
mod world;

use crate::threads::Job;
use crate::world::World;
use optics::{Color, Scene};

ghost { from Rattle.fast.specs.Net use net };
ghost { from Rattle.optics.specs.May use ◌∈◌ };
ghost { from Rattle.optics.specs.Picture use picture, ◌÷◌ };

/// The slack that this renderer takes.
const EPSILON: f32 = 3e-5;
const PACKETS: usize = 32;

/// For every scene this ends, doesn't panic, and gives a picture that the spec allows.
/// Waiting for a thread takes a level of the lock order, and building the tree takes up to 100.
pub fn render<level l>(scene: &Scene) -> Vec<Color>
where
    l >= 1,
    logic l
    ensures { result ∈ picture (3 ÷ 100_000) net scene.now }
    total_if { 100 < this-call.lock_limit }
{
    Job {
        scene,
        world: &World::new(scene),
    }
    .up_to(scene.width as u32 * scene.height as u32)
}
