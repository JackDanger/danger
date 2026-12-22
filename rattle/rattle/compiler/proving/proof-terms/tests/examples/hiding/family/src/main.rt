// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A returned `impl Trait` may hide a generic associated type at a type.

trait Weighs {
    fn weight(&self) -> u8;
}

impl Weighs for u8 {
    fn weight(&self) -> u8 {
        *self
    }
}

trait Packs {
    type Packed<T>: Weighs + Drop;

    fn pack<T: Drop>(item: T) -> Self::Packed<T>;
}

struct Crate;

impl Packs for Crate {
    type Packed<T> = u8;

    fn pack<T: Drop>(_item: T) -> u8 {
        7
    }
}

fn packed<P: Packs>() -> impl Weighs + Drop {
    P::pack(true)
}

fn weigh<P: Packs>() -> u8 {
    packed::<P>().weight()
}

fn main() -> u8 {
    weigh::<Crate>()
}
