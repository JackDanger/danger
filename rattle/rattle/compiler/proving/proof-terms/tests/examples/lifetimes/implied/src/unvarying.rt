// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure assumes what an invariant type in its header implies, since its body can't shorten that.

use core::cell::Cell;

trait Window {
    fn whole(self) -> Self;
}

impl<T> Window for &[T] {
    fn whole(self) -> Self {
        self
    }
}

fn empty<S: Window>() -> Cell<Option<S>> {
    Cell::new(None)
}

fn made_by_a_closure<'a, 'b>() -> Cell<Option<&'a [&'b u8]>> {
    let make = || empty::<&[&u8]>();
    make()
}

fn made_by_two<'a, 'b>() -> Cell<Option<&'a [&'b u8]>> {
    let outer = || {
        let inner = || empty::<&[&u8]>();
        inner()
    };
    outer()
}

fn nowhere<S: Window>() -> *mut S {
    core::ptr::null_mut()
}

fn behind_a_pointer<'a, 'b>() -> *mut &'a [&'b u8] {
    let make = || nowhere::<&[&u8]>();
    make()
}
