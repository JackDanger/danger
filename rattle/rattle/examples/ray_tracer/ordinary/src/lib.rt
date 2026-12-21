// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that a scene is ordinary: it has no z-fighting, nor anything else that would leave its
//! light infinite or ambiguous. Only the contract of `check` has to be read.

#![total]

mod camera;
mod search;
mod ties;

use optics::{Point, Scene, Shape, Thing};

ghost { from Rattle.equation.specs.Ordinary use IsOrdinary };
ghost { from Rattle.ordinary.specs.Flaws use IsFine };

#[derive(Clone, Copy)]
pub enum Flaw {
    /// They share some surface, but differ in color, gloss or glow.
    ZFighting(Shape, Shape),
    /// Its color has a channel of 255.
    TooWhite(Shape),
    HoldsTheEye(Shape),
    FlatBlock(Shape),
    FlatView,
    PointSun,
}

/// It also refuses some ordinary scenes, such as those with hidden z-fighting or a flat block.
/// Its time is quadratic in the number of blocks that overlap at one place.
pub fn check<level l>(scene: &Scene) -> Result<(), Flaw>
where
    l >= 1,
    logic l
    ensures { result ≡ Ok tt → IsOrdinary scene.now }
{
    if scene.sun.radius == 0 {
        return Err(Flaw::PointSun);
    }
    if camera::is_flat(scene.camera) {
        return Err(Flaw::FlatView);
    }
    for thing in &scene.things {
        check_alone(*thing, scene.camera.eye)?;
    }
    search::by_halves(&scene.things, search::DEPTH)
}

fn check_alone(thing: Thing, eye: Point) -> Result<(), Flaw>
    ensures { result ≡ Ok tt → IsFine eye thing }
{
    let Thing { shape, color, .. } = thing;
    if color.red == 255 || color.green == 255 || color.blue == 255 {
        return Err(Flaw::TooWhite(shape));
    }
    if !ties::overlap(shape, shape) {
        return Err(Flaw::FlatBlock(shape));
    }
    if camera::is_inside(eye, shape) {
        return Err(Flaw::HoldsTheEye(shape));
    }
    Ok(())
}
