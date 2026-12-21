// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The test takes `kernel`'s MIR away, and links its code instead. This crate stands in for `core`.

#[lang = "prelude"]
mod prelude {}

#[intrinsic = "atomic_load"]
unsafe fn atomic_load<T>(source: *const T) -> T;

/// Only `kernel` reads it, so it has to keep its bytes when the two that nothing reads lose theirs.
static MASK: u64 = 15;

static UNREAD: u64 = 0x5eed_0f0f_abcd_1234;

static ALSO_UNREAD: u64 = 2;

fn kernel(state: &mut u64, word: u64) -> u64 {
    *state = *state ^ word;
    *state & unsafe { atomic_load(&raw const MASK) }
}

fn same<T>(it: T) -> T {
    it
}

fn main() -> u8 {
    let mut state = 5;
    let first = kernel(&mut state, same(3));
    let _unused = kernel(&mut state, 64);
    (first ^ state) as u8
}
