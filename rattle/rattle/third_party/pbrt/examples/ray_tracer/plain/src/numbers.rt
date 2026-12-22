// pbrt is Copyright(c) 1998-2020 Matt Pharr, Wenzel Jakob, and Greg Humphreys.
// The pbrt source code is licensed under the Apache License, Version 2.0.
// SPDX: Apache-2.0
// Modified by Anthropic, 2026-12-14

//! From integers to floats, and back.

#![dialect(Rust)]

use crate::vector::Vec3;
use core::f64::consts::TAU;
use optics::{Color, Point};

ghost { from Rattle.optics.specs.Light use on_sphere };
ghost { from Rattle.optics.specs.May use ◌∈◌ };
ghost { from Rattle.optics.specs.Picture use develop };
ghost { from Rattle.optics.specs.Space use color, fixed, point };
ghost {
  from Rattle.plain.specs.Refines use IsAbout, IsMean, IsOnSphere, across, die, fraction, ◌≈◌, ◌≋◌
};

pub fn fixed(n: i16) -> f64
    ensures { result ≈ fixed n }
{
    n as f64 / 32768.0
}

pub fn point(p: Point) -> Vec3
    ensures { result ≋ point p }
{
    Vec3 {
        x: fixed(p.x),
        y: fixed(p.y),
        z: fixed(p.z),
    }
}

pub fn fraction(byte: u8) -> f64
    ensures { result ≈ fraction byte }
{
    byte as f64 / 255.0
}

pub fn color(c: Color) -> Vec3
    ensures { result ≋ color c }
{
    Vec3 {
        x: fraction(c.red),
        y: fraction(c.green),
        z: fraction(c.blue),
    }
}

pub fn die(face: u16) -> f64
    ensures { result ≈ die face }
{
    (face as f64 + 0.5) / 65536.0
}

pub fn on_sphere(a: u16, b: u16) -> Vec3
    ensures { IsOnSphere result (on_sphere (die a) (die b)) }
{
    let z = 1.0 - 2.0 * die(a);
    let radius = (1.0 - z * z).sqrt();
    let (sin, cos) = (TAU * die(b)).sin_cos();
    Vec3 {
        x: radius * cos,
        y: radius * sin,
        z,
    }
}

/// How far across the picture a sample is, from 0 to 1.
pub fn across(pixel: u32, face: u16, pixels: u16) -> f64
    requires { pixel < pixels }
    ensures { IsAbout result (across pixel face pixels) }
{
    (pixel as f64 + die(face)) / pixels as f64
}

pub fn develop<level l>(light: f64) -> u8
where
    l >= 1,
    logic l
    ensures { (exact : _) → IsMean light exact → result ∈ develop exact }
{
    let tone = light / (light + 1.0 / 32.0);
    (255.0 * tone + 0.5) as u8
}
