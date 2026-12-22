// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `try_with` panics only if the initializer or the closure does.

#![never_panics]

use std::cell::Cell;

std::thread_local! {
    static LIMIT: u8 = 7;
    static LAST: Cell<u8> = const { Cell::new(0) };
}

pub fn limit() -> Option<u8> {
    LIMIT.try_with(|it| *it).ok()
}

pub fn swapped(new: u8) -> Option<u8> {
    LAST.try_with(|it| it.replace(new)).ok()
}
