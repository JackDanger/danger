// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The contract of `ordinary::check` would let it refuse everything. This tests that it accepts
//! near misses, and gives the right reason for each refusal.

#![dialect(Rust)]

use optics::{Camera, Color, Point, Scene, Shape, Sun, Thing};
use ordinary::{Flaw, check};

fn point([x, y, z]: [i16; 3]) -> Point {
    Point { x, y, z }
}

fn red(red: u8) -> Color {
    Color {
        red,
        green: 0,
        blue: 0,
    }
}

fn ball(center: [i16; 3], radius: i16, shade: u8) -> Thing {
    thing(
        Shape::Ball {
            center: point(center),
            radius,
        },
        shade,
    )
}

fn block(low: [i16; 3], high: [i16; 3], shade: u8) -> Thing {
    thing(
        Shape::Block {
            low: point(low),
            high: point(high),
        },
        shade,
    )
}

fn thing(shape: Shape, shade: u8) -> Thing {
    Thing {
        shape,
        color: red(shade),
        gloss: 0,
        glow: red(0),
    }
}

/// A ball over a checkered floor.
fn scene() -> Scene {
    let mut things = vec![ball([0, 50, 0], 9, 0)];
    for x in 0..100i16 {
        for z in 0..100i16 {
            things.push(block([x, 0, z], [x + 1, 2, z + 1], ((x + z) % 2) as u8));
        }
    }
    let [eye, corner, right, down] = [[0, 99, 0], [-9, 9, 9], [18, 0, 0], [0, -18, 0]].map(point);
    let camera = Camera {
        eye,
        corner,
        right,
        down,
    };
    let sun = Sun {
        center: eye,
        radius: 1,
        color: red(255),
    };
    Scene {
        things,
        sun,
        sky: red(255),
        camera,
        width: 1,
        height: 1,
        noise: Vec::new(),
    }
}

fn with(extra: Thing) -> Option<Flaw> {
    let mut scene = scene();
    scene.things.push(extra);
    check(&scene).err()
}

fn main() {
    let fights = |extra| matches!(with(extra), Some(Flaw::ZFighting(..)));

    // A rug may lie on the floor or sink into it, but not be flush with it.
    assert!(with(block([-1, 2, -1], [101, 3, 101], 7)).is_none());
    assert!(with(block([-1, 1, -1], [101, 3, 101], 7)).is_none());
    assert!(fights(block([-1, 1, -1], [101, 2, 101], 7)));

    // A copy of a tile or of the ball has to look the same.
    assert!(with(block([50, 0, 50], [51, 2, 51], 0)).is_none());
    assert!(fights(block([50, 0, 50], [51, 2, 51], 1)));
    let twin = ball([0, 50, 0], 9, 0);
    assert!(with(twin).is_none());
    assert!(fights(Thing { gloss: 1, ..twin }));
    assert!(fights(Thing { glow: red(1), ..twin }));

    assert!(with(ball([0, 50, 0], 48, 254)).is_none());
    assert!(matches!(with(ball([0, 50, 0], 48, 255)), Some(Flaw::TooWhite(_))));
    assert!(matches!(with(ball([0, 50, 0], 49, 254)), Some(Flaw::HoldsTheEye(_))));
    assert!(matches!(with(block([0, 9, 0], [9, 99, 9], 0)), Some(Flaw::HoldsTheEye(_))));
    assert!(matches!(with(block([0, 9, 0], [9, 9, 9], 0)), Some(Flaw::FlatBlock(_))));

    let mut scene = scene();
    scene.camera.corner.z = 0;
    assert!(matches!(check(&scene), Err(Flaw::FlatView)));
    scene.sun.radius = 0;
    assert!(matches!(check(&scene), Err(Flaw::PointSun)));
}
