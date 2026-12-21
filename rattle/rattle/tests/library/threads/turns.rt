// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each thread wakes the other while it holds the mutex, which that often finds taken. On one core, a turn
//! should take microseconds, and not tens of them.

use std::sync::{Condvar, Mutex};
use std::thread;

fn take_turns(count: &Mutex<u32>, changed: &Condvar, own: u32) {
    for _ in 0..1000u32 {
        let mut guard = changed.wait_while(count.lock(), |it| *it % 2 != own);
        *guard = guard.wrapping_add(1);
        changed.notify_all();
    }
}

fn main() -> u8 {
    let (count, changed) = (Mutex::new(0), Condvar::new());
    thread::join(|| take_turns(&count, &changed, 0), || take_turns(&count, &changed, 1));
    if count.into_inner() == 2000 { 0 } else { 1 }
}
