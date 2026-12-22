// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each callee can also use an impl that rests on the default.

use sorted::{Key, Point};

trait Ranked: Key {}

impl Ranked for Point {}

fn as_object(point: &Point) -> &dyn Ranked
where
    Point: Key,
{
    point
}

mod by_x {
    use across::ByX;

    fn key_of(point: &sorted::Point) -> u8 {
        super::as_object(point).key()
    }
}

trait Shown {}

impl<T: Key> Shown for T {}

impl Shown for Point as Tersely {}

fn with_both<T: Key + Shown>() {}

fn with_one<T: Shown>() {}

fn by_blanket() {
    with_one::<Tersely>();
    with_both::<Tersely>();
}

// This is accepted, since `From<T> for T` doesn't fit the bound.
impl From<u8> for Point as Diagonal {
    fn from(x: u8) -> Point {
        Point { x, y: x }
    }
}

mod diagonal {
    use super::Diagonal;

    fn both() -> (sorted::Point, sorted::Point) {
        (sorted::Point::from(1u8), 2u8.into())
    }
}
