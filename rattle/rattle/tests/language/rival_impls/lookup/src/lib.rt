// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Blanket impls, which another crate's impls have to stay apart from.

#![dialect(Rust)]

pub trait Items {}

pub trait Lookup {
    fn look(&self) -> u8;
}

impl<S: Items> Lookup for S {
    fn look(&self) -> u8 {
        1
    }
}

trait Private {}

impl<T: Clone> Private for T {}

pub trait Sealed {}

impl<S: Private> Sealed for S {}

pub trait Holds<X> {}

struct Hidden;

impl<X> Holds<X> for Vec<Hidden> {}

pub trait Keeps<X> {}

impl<X, S: Holds<X>> Keeps<X> for S {}

pub struct Wrapper<T>(pub T);

impl<T> Lookup for Wrapper<T> {
    fn look(&self) -> u8 {
        3
    }
}
