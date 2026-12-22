// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pixel is the mean of its paths.

#![dialect(Rust)]

use crate::PACKETS;
use crate::paths::Paths;
use lanes::{Floats, Vectors};
use optics::Color;

ghost { from Rattle.fast.specs.Means use Develops, IsMean };

/// The tone curve's 1/32, for the light of 256 paths.
const MIDTONE: f32 = 8.0;

/// The spec adds up real numbers, so any order will do.
pub fn mean<level l>(paths: &[Paths; PACKETS]) -> Color
where
    l >= 1,
    logic l
    ensures { IsMean paths.now result }
{
    let mut totals = Vectors::all(0.0);
    for k in 0..PACKETS {
        totals = paths[k].light + totals;
    }
    let mut total = Vectors::all(0.0);
    for lane in 0..8 {
        total = totals.spread(lane) + total;
    }
    Color {
        red: develop(total.x),
        green: develop(total.y),
        blue: develop(total.z),
    }
}

/// Rounding to the nearest byte takes half of the spec's slack, and leaves the rest for the floats.
fn develop<level l>(total: Floats) -> u8
where
    l >= 1,
    logic l
    ensures { Develops (total 0) result }
{
    let tone = total / (total + Floats::all(MIDTONE));
    let level = Floats::all(255.0) * tone + Floats::all(0.5);
    level.get(0) as u8
}
