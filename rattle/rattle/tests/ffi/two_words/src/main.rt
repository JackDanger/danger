// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A result in two registers survives the freeing of a borrowed stack.

#[repr(C)]
#[derive(Clone, Copy)]
struct Pair {
    first: u64,
    second: u64,
}

type Callback = extern "C" fn(u64) -> Pair;

unsafe extern "C" {
    safe fn call_on_two_coroutines(callback: Callback) -> u64;

    safe fn suspend(coroutine: u64);
}

extern "C" fn take_turns(coroutine: u64) -> Pair {
    suspend(coroutine);
    Pair {
        first: 1,
        second: 100,
    }
}

/// The second call to return frees the stack that the first one left as the spare.
fn main() -> u8 {
    if call_on_two_coroutines(take_turns) == 202 {
        0
    } else {
        1
    }
}
