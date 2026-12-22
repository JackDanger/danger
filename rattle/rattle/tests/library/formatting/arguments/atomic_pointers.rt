// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::ptr;
use std::sync::atomic::{AtomicPtr, Ordering};

fn main() {
    let pointer = AtomicPtr::new(ptr::null_mut::<u8>());
    println!("{pointer:p} {pointer:?}");
    pointer.store(ptr::null_mut::<u8>().wrapping_add(0x2a0), Ordering::Relaxed);
    println!("{pointer:p} {pointer:?} {pointer:#p} [{pointer:>8p}]");
}
