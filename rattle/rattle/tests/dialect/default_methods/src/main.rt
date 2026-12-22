// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Default methods, with no proof written. The status is that of the first check to fail.

#![dialect(Rust)]

trait Shape {
    fn sides(&self) -> u8;

    /// It calls a later default, which an impl may replace.
    fn corners(&self) -> u8 {
        if self.is_round() { 0 } else { self.sides() }
    }

    fn is_round(&self) -> bool {
        false
    }

    /// It needs itself, through a bound.
    fn corners_of(&self, copies: u8) -> u8 {
        if copies == 0 { 0 } else { self.corners() + count(self, copies - 1) }
    }
}

fn count<S: Shape>(shape: &S, copies: u8) -> u8 {
    shape.corners_of(copies)
}

struct Square;

impl Shape for Square {
    fn sides(&self) -> u8 {
        4
    }
}

struct Circle;

impl Shape for Circle {
    fn sides(&self) -> u8 {
        1
    }

    fn is_round(&self) -> bool {
        true
    }
}

struct Clipped<'a, S>(&'a S);

impl<S: Shape> Shape for Clipped<'_, S> {
    fn sides(&self) -> u8 {
        self.0.corners() + 1
    }
}

trait Source {
    type Item;

    fn next(&mut self) -> Self::Item;
}

/// Its default's signature has a supertrait's type.
trait Skipping: Source {
    fn second(&mut self) -> Self::Item {
        self.next();
        self.next()
    }
}

struct Repeat<'a>(&'a u8);

impl<'a> Source for Repeat<'a> {
    type Item = &'a u8;

    fn next(&mut self) -> &'a u8 {
        self.0
    }
}

impl Skipping for Repeat<'_> {}

fn main() -> u8 {
    let (square, circle, zero) = (Square, Circle, 0);
    if square.corners_of(3) != 12 {
        1
    } else if count(&circle, 2) != 0 {
        2
    } else if count(&Clipped(&square), 2) != 10 {
        3
    } else {
        *Repeat(&zero).second()
    }
}
