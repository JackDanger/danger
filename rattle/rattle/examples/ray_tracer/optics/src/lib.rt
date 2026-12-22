// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a scene is. Every `Scene` is valid, and `specs/` says how it looks.

#![total]

#[derive(Drop)]
pub struct Scene {
    /// Where two things share a face, either may show.
    pub things: Vec<Thing>,
    pub sun: Sun,
    pub sky: Color,
    pub camera: Camera,
    pub width: u16,
    pub height: u16,
    /// Random numbers for each pixel in turn. They repeat if there are too few.
    pub noise: Vec<[u16; 16]>,
}

#[derive(Clone, Copy)]
pub struct Thing {
    pub shape: Shape,
    pub color: Color,
    /// 0 is matte and 255 is a mirror.
    pub gloss: u8,
    /// The light that it gives off.
    pub glow: Color,
}

#[derive(Clone, Copy)]
pub enum Shape {
    Ball { center: Point, radius: i16 },
    Block { low: Point, high: Point },
}

/// A light infinitely far away, in the direction `center`. A larger `radius` softens shadows.
/// It lights only matte things, and isn't seen itself.
#[derive(Clone, Copy)]
pub struct Sun {
    pub center: Point,
    pub radius: i16,
    pub color: Color,
}

/// `corner` leads from the eye to the picture's top left. `right` and `down` are its edges.
#[derive(Clone, Copy)]
pub struct Camera {
    pub eye: Point,
    pub corner: Point,
    pub right: Point,
    pub down: Point,
}

/// A place or a direction, in units of 1/32768. A longer direction is aimed more exactly.
#[derive(Clone, Copy)]
pub struct Point {
    pub x: i16,
    pub y: i16,
    pub z: i16,
}

#[derive(Clone, Copy)]
pub struct Color {
    pub red: u8,
    pub green: u8,
    pub blue: u8,
}
