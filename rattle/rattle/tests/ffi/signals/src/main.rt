// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! C's signal handlers may interrupt the runtime that builds tables.

use core::mem::size_of;

unsafe extern "C" {
    safe fn start_timer();
    safe fn tick_count() -> i32;
}

trait Base {
    fn id(&self) -> u64;
}

trait Shape: Base {}

struct Square;

impl Base for Square {
    fn id(&self) -> u64 {
        1
    }
}

impl Shape for Square {}

struct Left<T>(u8, T);

struct Right<T>(u8, T);

/// Makes 2^levels first calls.
fn build<T>(levels: u8) -> usize {
    if levels == 0 {
        return size_of::<T>();
    }
    build::<Left<T>>(levels - 1) + build::<Right<T>>(levels - 1)
}

#[inline(never)]
fn upcast(shape: &dyn Shape) -> &dyn Base {
    shape
}

fn main() -> u8 {
    start_timer();
    if build::<u8>(12) != 13 << 12 {
        return 1;
    }

    let end = tick_count() + 200;
    while tick_count() < end {
        if upcast(&Square).id() != 1 {
            return 2;
        }
    }
    0
}
