// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The crate's mark is on what its derives give, and on no function whose body is written.

#![total(derives)]

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Point {
    x: u8,
    y: u8,
}

#[total]
pub fn is_first(point: Point) -> bool {
    point == Point::default() || point < Point { x: 0, y: 1 }
}

pub fn never_ends() {
    loop {}
}

pub fn may_panic(found: Option<u8>) -> u8 {
    found.unwrap()
}

pub trait Steps {
    fn step(&self) -> u8;

    fn wait(&self) {
        loop {}
    }
}

impl Steps for Point {
    #[total]
    fn step(&self) -> u8 {
        self.x
    }
}

/// Each impl says when the method ends.
impl Steps for u8 {
    fn step(&self) -> u8 {
        loop {}
    }
}

#[total]
pub fn step_of(point: &Point) -> u8 {
    point.step()
}
