// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A static whose type says what it owns. Its author proves its first value, but not its uses.

use core::marker::Owns;
use core::ptr::NonNull;

pub struct Token<T>(T, NonNull<u8>);

unsafe impl<T> Owns for Token<T> {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.owns_nothing };
}

unsafe impl<T: Send + Sync> Sync for Token<T> {}

/// Its type depends on the target, and its pointer is to nothing.
static TOKEN: Token<usize> = Token(0, unsafe { NonNull::new_unchecked(8 as *mut u8) });

pub fn token() -> &'static Token<usize> {
    &TOKEN
}
