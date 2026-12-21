// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The two file formats.

use optics::{Camera, Color, Point, Scene, Shape, Sun, Thing};
use std::array;

ghost { use Rattle.claim.specs.Files as spec };

#[derive(Clone, Copy)]
pub struct Bytes<'a> {
    pub rest: &'a [u8],
}

impl Bytes<'_> {
    fn at(self, skip: u64) -> Self
        ensures { result.rest.now ≡ drop skip self.rest.now }
    {
        Bytes {
            rest: &self.rest[skip.min(self.rest.len() as u64) as usize..],
        }
    }

    fn byte(self) -> u8
        ensures { result ≡ spec.byte self.rest.now }
    {
        if self.rest.is_empty() {
            0
        } else {
            self.rest[0]
        }
    }

    fn word(self) -> u16
        ensures { result ≡ spec.word self.rest.now }
    {
        self.byte() as u16 + 256 * self.at(1).byte() as u16
    }

    fn long(self) -> u32
        ensures { result ≡ spec.long self.rest.now }
    {
        self.word() as u32 + 65536 * self.at(2).word() as u32
    }

    fn number(self) -> i16
        ensures { result ≡ spec.number self.rest.now }
    {
        self.word().cast_signed()
    }

    fn point(self) -> Point
        ensures { result ≡ spec.point self.rest.now }
    {
        Point {
            x: self.number(),
            y: self.at(2).number(),
            z: self.at(4).number(),
        }
    }

    fn color(self) -> Color
        ensures { result ≡ spec.color self.rest.now }
    {
        Color {
            red: self.byte(),
            green: self.at(1).byte(),
            blue: self.at(2).byte(),
        }
    }

    fn thing(self) -> Thing
        ensures { result ≡ spec.thing self.rest.now }
    {
        let shape = match self.at(7).byte() {
            0 => Shape::Ball {
                center: self.at(8).point(),
                radius: self.at(14).number(),
            },
            _ => Shape::Block {
                low: self.at(8).point(),
                high: self.at(14).point(),
            },
        };
        Thing {
            color: self.color(),
            gloss: self.at(3).byte(),
            glow: self.at(4).color(),
            shape,
        }
    }

    fn throw(self) -> [u16; 16]
        ensures { result ≡ spec.throw self.rest.now }
    {
        array::from_fn(
            move |i|
                requires { i < 16 }
            { self.at(2 * i as u64).word() },
        )
    }

    fn sun(self) -> Sun
        ensures { result ≡ spec.sun self.rest.now }
    {
        Sun {
            center: self.point(),
            radius: self.at(6).number(),
            color: self.at(8).color(),
        }
    }

    fn camera(self) -> Camera
        ensures { result ≡ spec.camera self.rest.now }
    {
        let (eye, corner) = (self.point(), self.at(6).point());
        Camera {
            eye,
            corner,
            right: self.at(12).point(),
            down: self.at(18).point(),
        }
    }

    pub fn scene(self) -> Scene
        ensures { result ≡ spec.scene self.rest.now }
    {
        let (width, height) = (self.word(), self.at(2).word());
        let (camera, sun, sky) = (self.at(4).camera(), self.at(28).sun(), self.at(39).color());
        let count = self.at(42).long() as u64;
        let (mut things, mut noise) = (Vec::new(), Vec::new());
        for i in 0..count {
            things.push(self.at(50).at(20 * i).thing());
        }
        for j in 0..self.at(46).long() as u64 {
            noise.push(self.at(50 + 20 * count).at(32 * j).throw());
        }
        Scene {
            width,
            height,
            camera,
            sun,
            sky,
            things,
            noise,
        }
    }
}

pub fn ppm(scene: &Scene, pixels: &[Color]) -> Vec<u8>
    ensures { result ≡ spec.ppm scene.now pixels.now }
{
    let mut file = format!("P6 {} {} 255\n", scene.width, scene.height).into_bytes();
    for pixel in pixels {
        file.extend_from_slice(&[pixel.red, pixel.green, pixel.blue]);
    }
    file
}
