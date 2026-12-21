// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Impls whose types have lifetimes.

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

impl<'a, T: Shape> Shape for &'a T {
    fn side(&self) -> u8 {
        T::side(*self)
    }
}

#[derive(Clone, Copy)]
pub struct R<'a, 'b>(pub &'a &'b u8);

impl<'a, 'b: 'a> Shape for R<'a, 'b> {
    fn side(&self) -> u8 {
        **self.0
    }
}

#[derive(Drop)]
pub struct M<'a>(pub &'a mut u8);

impl Shape for M<'_> {
    fn side(&self) -> u8 {
        *self.0
    }
}

pub fn run() -> u8 {
    let mut x = 3;
    let y = 3;
    let r = &y;
    let m = M(&mut x);
    any(&&A) & any(&R(&r)) & any(&m) & m.area()
}
