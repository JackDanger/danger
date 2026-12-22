// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `impl Trait` whose real type is an associated type that takes types.

pub trait Size: Drop {
    fn size(&self) -> u8;
}

#[derive(Drop)]
pub struct One;

impl Size for One {
    fn size(&self) -> u8 {
        1
    }
}

pub trait Family {
    type Of<X>: Size;

    fn make<X>() -> Self::Of<X>;
}

impl Family for u8 {
    type Of<X> = One;

    fn make<X>() -> One {
        One
    }
}

fn hide<F: Family>() -> impl Size {
    F::make::<u8>()
}

pub fn size() -> u8 {
    hide::<u8>().size()
}
