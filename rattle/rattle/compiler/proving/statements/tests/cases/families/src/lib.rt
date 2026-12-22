// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An associated type that takes both a lifetime and a type, reached through an impl.

pub trait Lend {
    type Of<'a, T> where T: 'a;
}

pub struct Refs;

impl Lend for Refs {
    type Of<'a, T> = &'a T where T: 'a;
}

pub struct Plain;

impl Lend for Plain {
    type Of<'a, T> = T where T: 'a;
}

pub trait Gives {
    type Out;
}

pub struct Through<F>(F);

impl<F: Lend> Gives for Through<F> {
    type Out = F::Of<'static, u8>;
}

pub trait Holds {
    type Held: Gives;
}

pub struct HoldsRefs;

impl Holds for HoldsRefs {
    type Held = Through<Refs>;
}

pub struct HoldsPlain;

impl Holds for HoldsPlain {
    type Held = Through<Plain>;
}
