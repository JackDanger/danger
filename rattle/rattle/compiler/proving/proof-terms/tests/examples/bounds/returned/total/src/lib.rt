// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total functions that hide one of their own parameters. Each method of the result ends if the real one does.

#![total]

pub trait Shape {
    fn sides(&self) -> u8;
}

pub fn hidden<T: Shape + Drop>(shape: T) -> impl Shape + Drop {
    shape.sides();
    shape
}

struct Wrapper<T>(T);

impl<T: Shape> Shape for Wrapper<T> {
    fn sides(&self) -> u8 {
        self.0.sides()
    }
}

pub fn wrapped<U: Drop, T: Shape>(_other: U, shape: T) -> impl Shape {
    Wrapper(shape)
}
