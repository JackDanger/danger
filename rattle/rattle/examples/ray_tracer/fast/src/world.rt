// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! All that is worked out once for a scene.

use crate::dice::Dice;
use crate::numbers::color;
use crate::surfaces::Table;
use crate::tree::Tree;
use lanes::Vectors;
use optics::Scene;
use std::thread;

ghost { from Rattle.fast.specs.Pixels use IsWorld };

#[derive(Drop)]
pub struct World {
    pub tree: Tree,
    pub surfaces: Table,
    pub dice: Dice,
    pub sky: Vectors,
    pub sun: Vectors,
}

impl<level l> World
where
    l >= 1,
    logic l
{
    pub fn new(scene: &Scene) -> World
        ensures { IsWorld scene.now result }
        total_if { 100 < this-call.lock_limit }
    {
        let things = scene.things.as_slice();
        let (surfaces, tree) = thread::join(
            move || Table::new(things),
            move ||
                total_if { 100 < this-call.lock_limit }
            { Tree::new(things) },
        );
        let (sky, sun) = (color(scene.sky), color(scene.sun.color));
        World {
            tree,
            surfaces,
            dice: Dice::new(),
            sky,
            sun,
        }
    }
}
