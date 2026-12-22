// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each kind of method that a bound may have.

use crate::Layer;

pub trait Left {
    fn left(x: u8) -> u8;
    fn far_left(x: &u8, y: bool);
}

pub trait Right {
    fn right();
    fn with<U: Left>();
}

pub trait Both: Left + Right {
    fn both();
}

impl Left for u8 {
    fn left(x: u8) -> u8 {
        x
    }

    fn far_left(_: &u8, _: bool) {}
}

impl Right for u8 {
    fn right() {}

    fn with<U: Left>() {}
}

impl Both for u8 {
    fn both() {}
}

impl<T: Both> Left for Layer<T> {
    fn left(x: u8) -> u8
        total_if { T-Left.left-total_if this-call x }
        panics_only_if { T-Left.left-allows this-call x panic }
        spec defaults {
            record { ends = λ bounds. (bounds.0).0 x; panics = λ cause. inl (inl (x, cause)) }
        }
    {
        T::left(x)
    }

    fn far_left(x: &u8, y: bool) {
        T::far_left(x, y)
    }
}

impl<T: Both> Right for Layer<T> {
    fn right() {}

    fn with<U: Left>() {
        T::with::<U>()
    }
}

impl<T: Both> Both for Layer<T> {
    fn both() {}
}

fn here<T: Both>() {
    T::both()
}

pub fn layers() {
    here::<Layer<Layer<Layer<u8>>>>()
}

pub fn over_two_bounds<T: Both, U: Left>() {
    here::<Layer<Layer<Layer<T>>>>();
    <Layer<Layer<T>> as Right>::with::<U>();
    T::with::<Layer<Layer<T>>>()
}
