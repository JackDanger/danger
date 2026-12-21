// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl whose trait has a projection for an argument keeps its forwarders.

#[derive(Clone, Copy)]
pub struct A;

pub trait Src {
    type Item: Copy;

    fn next(&self) -> Self::Item;
}

impl Src for A {
    type Item = u8;

    fn next(&self) -> u8 {
        3
    }
}

pub trait Gives<T> {
    fn give(&self) -> T;

    fn again(&self) -> T {
        self.give()
    }
}

#[derive(Clone, Copy)]
pub struct W<T>(pub T);

impl<T: Src> Gives<T::Item> for W<T> {
    fn give(&self) -> T::Item {
        self.0.next()
    }
}

pub fn any<X, T: Gives<X>>(t: &T) -> X {
    t.again()
}

pub fn run() -> u8 {
    any(&W(A)) & W(A).again()
}
