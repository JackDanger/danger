// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A thread local whose type has parts that other crates hide.

#![dialect(Rust)]

use std::cell::Cell;

thread_local!(static COUNT: Cell<u8> = Cell::new(41));

fn main() -> u8 {
    COUNT.set(COUNT.get() + 1);
    COUNT.get()
}
