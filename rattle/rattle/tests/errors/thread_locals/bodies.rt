// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A thread local starts as zeros, and only unsafe code may name it.

#[thread_local]
static COUNT: u8 = 0;

#[thread_local]
static NOT_ZERO: (u8, [u16; 2]) = (0, [0, 5]);

#[thread_local]
static AN_ENUM: Option<u8> = None;

static ADDRESS: &u8 = unsafe { &COUNT };

fn outlives_its_thread() -> &'static u8 {
    &COUNT
}

fn assigns() {
    unsafe { COUNT = 1 };
}

fn main() -> u8 {
    COUNT
}

#[thread_local]
static A_CLOSURE: u8 = { let _unused = || 1u8; 0 };
