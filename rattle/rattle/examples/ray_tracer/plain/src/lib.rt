// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A plain path tracer. Its functions follow the spec's, step for step, with floats for reals.
//!
//! Only the contract of `render` has to be read. The others are lemmas on the way to it.
//! In them, `step allows P` says that some result of the spec's step meets P. `≈`, `Tracks`,
//! `Shines` and the like, from `specs/Refines.antt`, say that floats are near reals.
//!
//! Start at `picture`, then `light` and `ray`. Files in the Rust dialect rule out NaNs in their
//! contracts, and not at each operator.

#![total]

mod dice;
mod light;
mod numbers;
mod picture;
mod ray;
mod vector;

use optics::{Color, Scene};

ghost { from Rattle.optics.specs.May use ◌∈◌ };
ghost { from Rattle.optics.specs.Picture use picture, ◌÷◌ };
ghost { from Rattle.plain.specs.Lines use lines };

/// The slack that this renderer takes. A scene is 2 wide.
const EPSILON: f64 = 1e-9;

#[derive(Clone, Copy)]
struct Tracer<'a> {
    scene: &'a Scene,
}

/// For every scene this ends, doesn't panic, and gives a picture that the spec allows.
pub fn render<level l>(scene: &Scene) -> Vec<Color>
where
    l >= 1,
    logic l
    ensures { result ∈ picture (1 ÷ 1_000_000_000) lines scene.now }
{
    let mut pixels = Vec::new();
    for at in 0..scene.width as u32 * scene.height as u32 {
        pixels.push(Tracer { scene }.pixel(at));
    }
    pixels
}
