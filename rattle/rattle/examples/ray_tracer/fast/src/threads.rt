// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The spec gives pixels no order, so threads share them out.

use crate::pixel::Pixel;
use crate::world::World;
use optics::{Color, Scene};
use std::thread;

ghost { from Rattle.fast.specs.Bands use HasPixels, band, first };
ghost { from Rattle.optics.specs.May use ◌∈◌ };

/// Many more than there are cores, so that the scheduler evens out the load.
const THREADS: u32 = 256;

#[derive(Clone, Copy)]
pub struct Job<'a> {
    pub scene: &'a Scene,
    pub world: &'a World,
}

impl<level l> Job<'_>
where
    l >= 1,
    logic l
{
    /// A new thread takes a band of pixels off the end, and this one goes on with the rest.
    pub fn up_to(self, end: u32) -> Vec<Color>
        requires { HasPixels self end }
        ensures { result ∈ first self end }
        total_if { 2 < this-call.lock_limit }
    {
        if end == 0 {
            return Vec::new();
        }
        let all = self.scene.width as u32 * self.scene.height as u32;
        let start = end.saturating_sub(all / THREADS + 1);
        let (mut last, mut colors) = thread::join(
            move || self.band(start, end - start),
            move ||
                requires { HasPixels self start }
                total_if { 2 < this-call.lock_limit }
            { self.up_to(start) },
        );
        colors.append(&mut last);
        colors
    }

    fn band(self, start: u32, count: u32) -> Vec<Color>
        requires { HasPixels self (start + count) }
        ensures { result ∈ band self start count }
    {
        let (mut pixel, mut colors) = (Pixel::new(), Vec::new());
        for i in 0..count {
            colors.push(pixel.render(self.scene, self.world, start + i));
        }
        colors
    }
}
