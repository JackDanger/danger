// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A struct with a private field of an associated type, which `copies` copies.

pub trait Curve {
    type Field: Copy;
}

pub struct Point<C: Curve> {
    pub tag: u8,
    coordinates: [Option<C::Field>; 2],
}

impl<C: Curve> Clone for Point<C> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<C: Curve> Copy for Point<C> {}
