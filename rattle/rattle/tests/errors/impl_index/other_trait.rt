// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// The first type's name gives its impl the key of `Clone` for `C`, which still has no `Clone`.

struct SomknaawpF17BGl;

trait Tr {}

impl Tr for SomknaawpF17BGl {}

struct C;

impl Copy for C {}

// Nor does a type that holds its `Clone` lose its id, as it would if that had two impls.

trait Kind {
    type Item;
}

struct By<T>(T);

impl<T: Clone> Kind for By<T> {
    type Item = u8;
}

struct Holds<K: Kind>(K::Item);

fn id() -> core::any::TypeId {
    core::any::TypeId::of::<Holds<By<C>>>()
}
