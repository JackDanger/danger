// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait whose methods name a struct that it bounds.

pub trait Shape: Copy {
    type Unit;

    fn view(self) -> View<Self>;

    fn count(view: &View<Self>) -> u8;

    fn view_again(self) -> View<Self> {
        self.view()
    }
}

pub trait Solid: Shape {
    fn side(self) -> View<Self>;
}

#[derive(Drop)]
pub struct View<S: Shape>(S);

impl Shape for u8 {
    type Unit = u8;

    fn view(self) -> View<u8> {
        View(self)
    }

    fn count(view: &View<u8>) -> u8 {
        view.0
    }
}

impl Solid for u8 {
    fn side(self) -> View<u8> {
        View(self)
    }
}

pub fn count_both<A: Shape, B: Solid>(a: A, b: B) -> bool {
    A::count(&a.view_again()) < B::count(&b.side())
}

pub fn count_bytes() -> bool {
    count_both(1u8, 2u8)
}
