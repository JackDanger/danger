// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A thread can use all of the stack that it asks for, whatever its thread locals take.

use std::thread;

const STACK_BYTES: usize = 64 << 10;

#[thread_local]
static LARGE: [u8; 100_000];

/// The frame may hold the array twice.
fn fill() -> u8 {
    let mut bytes = [1u8; STACK_BYTES / 2 - 512];
    let last = unsafe { &LARGE }[99_999] as usize + bytes.len() - 1;
    bytes[last] = 0;
    bytes[last] + bytes[0] - 1
}

fn main() -> u8 {
    thread::spawn_with_stack(STACK_BYTES, || fill()).join()
}
