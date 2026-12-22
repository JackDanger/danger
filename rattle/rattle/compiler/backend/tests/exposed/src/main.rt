// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! At O3, its verdict covers two copies of one method behind a `dyn`.

trait Shape {
    fn code(&self) -> u8;
}

#[derive(Drop)]
struct Dot;

impl Shape for Dot {
    fn code(&self) -> u8 {
        5
    }
}

#[derive(Drop)]
struct Flipped<T> {
    inner: T,
}

impl<T: Shape> Shape for Flipped<T> {
    fn code(&self) -> u8 {
        self.inner.code() ^ 2
    }
}

#[inline(never)]
fn through(shape: &dyn Shape) -> u8 {
    shape.code()
}

fn main() -> u8 {
    let once = Flipped { inner: Dot };
    let twice = Flipped { inner: Flipped { inner: Dot } };
    through(&once) ^ through(&twice)
}
