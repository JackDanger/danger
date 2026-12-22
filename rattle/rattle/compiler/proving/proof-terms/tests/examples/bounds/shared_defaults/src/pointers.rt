// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An inherited method as a value.

pub trait Shape {
    fn side(&self) -> u8;

    fn area(&self) -> u8 {
        self.side()
    }

    fn twice(&self) -> u8 {
        self.area()
    }
}

pub fn any<T: Shape>(it: &T) -> u8 {
    it.twice()
}

#[derive(Clone, Copy)]
pub struct A;

impl Shape for A {
    fn side(&self) -> u8 {
        3
    }
}

pub fn apply<F: Fn(&A) -> u8 + Drop>(f: F) -> u8 {
    3
}

pub fn run() -> u8 {
    let f: fn(&A) -> u8 = A::twice;
    f(&A) & apply(A::area)
}
