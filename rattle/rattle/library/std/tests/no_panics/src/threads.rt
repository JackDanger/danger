// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Nor can any order of the threads make these panic.

use std::sync::{Barrier, Once, OnceLock};
use std::thread;

#[partial]
pub fn cells(once: &Once, cell: &OnceLock<u32>) -> u32 {
    once.call_once(|| {});
    let _ = cell.set(1);
    let copy = cell.clone();
    cell.get_or_init(|| 2).wrapping_add(*copy.wait())
}

#[partial]
pub fn workers() -> u32 {
    let cell = OnceLock::new();
    let barrier = Barrier::new(2);
    thread::scope(|scope| {
        scope.spawn(|| barrier.wait().is_leader());
        let worker = scope.spawn(|| *cell.get_or_init(|| 1u32));
        barrier.wait();
        worker.join()
    })
}

#[partial]
pub fn detaches() {
    thread::spawn(|| 1u32);
}

#[partial]
pub fn built(bytes: Vec<u8>) -> usize {
    match thread::Builder::new().stack_size(1 << 20).spawn(move || bytes.len()) {
        Ok(handle) => handle.join(),
        Err(_) => 0,
    }
}

#[partial]
pub fn built_in_scope(bytes: &[u8]) -> usize {
    thread::scope(|scope| match thread::Builder::new().spawn_scoped(scope, || bytes.len()) {
        Ok(handle) => handle.join(),
        Err(_) => 0,
    })
}
