// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A struct is `Sync` by a field's written impl only if that impl's bounds hold, lifetimes included.

use core::cell::Cell;
use core::simd::Simd;

trait Lasting {}

struct Borrowed<'a>(&'a Cell<u8>);

impl Lasting for Borrowed<'static> {}

struct Shared<T: Lasting>(T);

unsafe impl<T: Lasting> Sync for Shared<T> {}

struct Holder<'a>(Shared<Borrowed<'a>>);

struct Group(Simd<u8, 16>);

fn share<T: Sync>(_: &T) {}

fn refused(holder: &Holder<'_>) {
    share(holder)
}

fn accepted(group: &Group) {
    share(group)
}
