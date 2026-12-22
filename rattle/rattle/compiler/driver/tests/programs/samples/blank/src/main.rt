// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Passes uninitialized room that is too large for a fixed place in a frame.
//! This crate stands in for `core`, since no other can name `uninit`.

#[lang = "prelude"]
mod prelude {}

#[lang = "maybe_uninit"]
struct MaybeUninit<T>;

#[intrinsic = "uninit"]
unsafe fn uninit<Room>() -> Room;

#[intrinsic = "forget"]
fn forget<T>(value: T);

#[intrinsic = "saturating_cast"]
fn saturating_cast<From, To>(value: From) -> To;

#[inline(never)]
fn take(room: MaybeUninit<[u8; 100000]>) -> u8 {
    forget(room);
    14
}

/// O3 leaves this cast to the baseline generator.
fn main() -> u8 {
    saturating_cast(take(unsafe { uninit() }) as u128 / 2)
}
