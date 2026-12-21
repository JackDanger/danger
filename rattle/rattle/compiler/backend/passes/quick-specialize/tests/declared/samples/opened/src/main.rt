// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A scope takes a pointer to a function that has no generics, and another makes a smaller table.

trait Shape: Clone + Drop {
    fn sides(&self) -> u64;
}

#[derive(Clone, Drop)]
struct Square(u64);

impl Shape for Square {
    fn sides(&self) -> u64 {
        self.0
    }
}

fn twice(count: u64) -> u64 {
    count * 2
}

fn apply(step: fn(u64) -> u64, count: u64) -> u64 {
    step(count)
}

fn through(shape: &dyn Shape) -> u64 {
    let copy = shape.clone();
    apply(twice, copy.sides())
}

trait Tall {
    fn height(&self) -> u64;
}

trait Wide {
    fn width(&self) -> u64;
}

trait Deep {
    fn depth(&self) -> u64;
}

impl Tall for Square {
    fn height(&self) -> u64 {
        self.0 + 1
    }
}

impl Wide for Square {
    fn width(&self) -> u64 {
        self.0 + 2
    }
}

impl Deep for Square {
    fn depth(&self) -> u64 {
        self.0 + 3
    }
}

fn area(shape: &(dyn Tall + Deep)) -> u64 {
    shape.height() * shape.depth()
}

fn face(shape: &(dyn Tall + Wide + Deep)) -> u64 {
    let fewer: &(dyn Tall + Deep) = shape;
    area(fewer) + shape.width()
}

fn main() -> u8 {
    (through(&Square(4)) + face(&Square(4)) - 49) as u8
}
