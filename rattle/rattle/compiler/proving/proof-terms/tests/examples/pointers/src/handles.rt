// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type's fields put a lifetime in a function pointer, and nothing changes that lifetime.

use core::marker::PhantomData;

struct Handle<T>(PhantomData<fn() -> T>);

fn handle_of<T: Copy>(_: T) -> Handle<T> {
    Handle(PhantomData)
}

fn of_a_literal() -> Handle<&'static str> {
    handle_of("text")
}

fn passed_on<'a>(it: Handle<&'a u8>) -> Handle<&'a u8> {
    it
}
