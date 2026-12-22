// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// This crate stands in for `core`, and lacks most of it.

#[lang = "prelude"]
mod prelude {}

fn closure() {
    let _f = || 1u8;
}

#[lang = "deref"]
trait Deref {
    type Target;

    fn deref(&self) -> &Self::Target;
}

fn read<P: Deref<Target = u8>>(pointer: &P) -> u8 {
    **pointer
}

fn write<P: Deref<Target = u8>>(pointer: &mut P) {
    **pointer = 1;
}
