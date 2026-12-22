// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

trait Takes<T> {}

trait Gives<'a> {
    type Item;
}

trait Holds {
    type Of<T>;
}

trait Lends {
    type Of<'a>;
}

// These are mistakes.

fn nested(_: &impl Takes<impl Copy>) {}

fn in_closure_bound(_: &impl Fn(impl Copy)) {}

fn in_pointer(_: fn() -> impl Copy) {}

fn with_no_trait<'a>(_: &impl 'a) {}

// These aren't supported yet.

fn in_a_projection<T: Holds>(it: T::Of<u8>) -> T::Of<impl Copy> {
    it
}

fn left_open<T: for<'a> Gives<'a>>(it: T) -> impl for<'a> Gives<'a> {
    it
}

fn gives_a_family<T: for<'a> Lends<Of<'a> = u8>>(it: T) -> impl for<'a> Lends<Of<'a> = u8> {
    it
}

fn inner_leaves_out(_: &u8) -> impl Iterator<Item = impl Copy + use<>> {
    0..1u8
}

trait Endless {
    type Next: Endless;
}

fn endless<T: Endless>(it: T) -> impl Endless {
    it
}
