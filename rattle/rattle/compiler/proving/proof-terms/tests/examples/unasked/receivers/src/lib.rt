// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A receiver's index has no goal in the dialect, even if the call's arguments write to the slice.

#![dialect(Rust)]

struct Gauge(u8);

impl Gauge {
    fn set(&mut self, level: u8) {
        self.0 = level;
    }
}

pub struct Tank {
    gauge: Gauge,
    queued: Option<u8>,
}

pub fn own(tanks: &mut [Tank], index: usize) {
    tanks[index]
        .gauge
        .set(tanks[index].queued.take().unwrap_or(0))
}

pub fn after_a_branch(tanks: &mut [Tank], index: usize, other: usize) {
    tanks[index].gauge.set({
        if other != index {
            tanks[other].queued = None;
        }
        1
    })
}

pub fn after_a_loop(tanks: &mut [Tank], index: usize) {
    tanks[index].gauge.set({
        for earlier in 0..index {
            tanks[earlier].queued = None;
        }
        1
    })
}
