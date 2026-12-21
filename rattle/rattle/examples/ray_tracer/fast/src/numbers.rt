// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From a scene's integers to floats.

#![dialect(Rust)]

use lanes::{Floats, Vectors};
use optics::{Color, Point};

ghost { from Rattle.fast.specs.Refines use triple, ◌≈◌, ◌≋◌, ◌≐◌, ◌≣◌ };
ghost { from Rattle.lemmas.specs.Integers use fraction };
ghost { from Rattle.optics.specs.Space use color, fixed, point };

pub fn fixed(n: i16) -> Floats
    ensures { (i : ℕ) → result i ≐ fixed n }
{
    Floats::all(n as f32) / Floats::all(32768.0)
}

pub fn point(p: Point) -> Vectors
    ensures { (i : ℕ) → triple result i ≣ point p }
{
    Vectors {
        x: fixed(p.x),
        y: fixed(p.y),
        z: fixed(p.z),
    }
}

pub fn fraction(byte: u8) -> Floats
    ensures { (i : ℕ) → result i ≈ fraction byte }
{
    Floats::all(byte as f32) / Floats::all(255.0)
}

pub fn color(c: Color) -> Vectors
    ensures { (i : ℕ) → triple result i ≋ color c }
{
    Vectors {
        x: fraction(c.red),
        y: fraction(c.green),
        z: fraction(c.blue),
    }
}
