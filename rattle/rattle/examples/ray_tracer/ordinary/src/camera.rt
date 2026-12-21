// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two tests of the camera, in exact arithmetic.

use optics::{Camera, Point, Shape};

ghost { from Rattle.optics.types use Ball };
ghost { from Rattle.ordinary.specs.Flaws use HasArea, InOrder, IsOutside };
ghost { from RattleIntegers.Integer use magnitude };

pub(crate) fn is_flat(camera: Camera) -> bool
    ensures { result ≡ false → HasArea camera }
{
    let Camera {
        right: u,
        down: v,
        corner: w,
        ..
    } = camera;
    let even = product(u.x, v.y, w.z) + product(u.y, v.z, w.x) + product(u.z, v.x, w.y);
    let odd = product(u.x, v.z, w.y) + product(u.y, v.x, w.z) + product(u.z, v.y, w.x);
    even == odd
}

pub(crate) fn is_inside(eye: Point, shape: Shape) -> bool
    ensures { result ≡ false → IsOutside eye shape }
{
    match shape {
        Shape::Ball { center, radius } => is_in_ball(eye, center, radius),
        Shape::Block { low, high } => in_order(low, eye) && in_order(eye, high),
    }
}

fn is_in_ball(eye: Point, center: Point, radius: i16) -> bool
    ensures { result ≡ false → IsOutside eye (Ball center radius) }
{
    let x = gap_squared(eye.x, center.x);
    let y = gap_squared(eye.y, center.y);
    let z = gap_squared(eye.z, center.z);
    x + y + z <= gap_squared(radius, 0)
}

fn in_order(p: Point, q: Point) -> bool
    ensures { result ≡ false → ¬ InOrder p q }
{
    p.x <= q.x && p.y <= q.y && p.z <= q.z
}

fn product(a: i16, b: i16, c: i16) -> i64
    ensures { result ≡ a *ℤ b *ℤ c }
    ensures size { magnitude result ≤ 2 ^ 48 }
{
    a as i64 * b as i64 * c as i64
}

fn gap_squared(a: i16, b: i16) -> i64
    ensures { result ≡ (a -ℤ b) *ℤ (a -ℤ b) }
    ensures size { magnitude result ≤ 2 ^ 32 }
{
    let gap = a as i64 - b as i64;
    gap * gap
}
