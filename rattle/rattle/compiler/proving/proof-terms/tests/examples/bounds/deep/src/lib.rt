// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each of these reaches antt's step limit if its proof grows exponentially.

pub trait Left {
    fn left() {}
    fn far_left() {}
}

pub trait Right {
    fn right() {}
    fn far_right() {}
}

pub trait Both: Left + Right {
    fn both() {}
}

pub struct Layer<T>(T);

impl Left for u8 {}
impl Right for u8 {}
impl Both for u8 {}

impl<T: Both> Left for Layer<T> {}
impl<T: Both> Right for Layer<T> {}
impl<T: Both> Both for Layer<T> {}

type Deep = Layer<Layer<Layer<Layer<u8>>>>;

fn here<T: Both>() {
    T::both()
}

fn anywhere<T: Both + Send + 'static, U: Both>() {
    T::left();
    U::right()
}

pub fn layers() {
    here::<Deep>();
    anywhere::<Deep, Deep>()
}

pub fn over_a_bound<T: Both>() {
    here::<Layer<Layer<Layer<T>>>>()
}

/// Its proof is also slow to generate, if each method works out the same witnesses again.
pub fn reversed(all: &[u8]) -> usize {
    all.iter().rev().rev().rev().rev().rev().count()
}

macro_rules! eight_more {
    ($first:expr, $all:ident) => {
        $first
            .chain($all.iter())
            .chain($all.iter())
            .chain($all.iter())
            .chain($all.iter())
            .chain($all.iter())
            .chain($all.iter())
            .chain($all.iter())
            .chain($all.iter())
    };
}

/// The same, if a witness's inner ones are written again wherever it repeats them.
pub fn joined(all: &[u8]) -> Option<&u8> {
    eight_more!(eight_more!(eight_more!(all.iter(), all), all), all).next()
}

/// Its impls need their bounds for longer than the call.
pub struct Kept<T>(T);

impl<T: Both + 'static> Left for Kept<T> {}
impl<T: Both + 'static> Right for Kept<T> {}
impl<T: Both + 'static> Both for Kept<T> {}

pub fn kept_inside() {
    here::<Layer<Kept<Layer<Kept<Deep>>>>>();
    anywhere::<Layer<Kept<Deep>>, Kept<Deep>>()
}

#[derive(Clone, Copy)]
pub struct Eight<T>(T, T, T, T, T, T, T, T);

type Huge<T> = Eight<Eight<Eight<Eight<Eight<Eight<T>>>>>>;

pub fn copy<T: Copy>(huge: &Huge<(T, u8)>) -> Huge<(T, u8)> {
    *huge
}
