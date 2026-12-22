// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// This dialect gives `T` a `Drop` bound, which the lang item may not have.

#![dialect(Rust)]

#[lang = "prelude"]
mod prelude {}

#[lang = "drop"]
trait Drop {
    fn drop(&mut self);
}

#[lang = "drop_for_mut"]
impl<'a, T> Drop for &'a mut T {
    fn drop(&mut self);
}

fn take<T>(_value: T) {}

fn pass(reference: &mut u8) {
    take(reference);
}
