// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Threads and atomics, with no `proofs/`.

#![dialect(Rust)]

use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering};
use std::lang::rust::native::thread;

fn elsewhere<T: Send + 'static, F: FnOnce() -> T + Send + 'static>(work: F) -> T {
    thread::spawn(work).join()
}

fn count_to(limit: u32) -> u32 {
    let count = Arc::new(AtomicU32::new(0));
    for _ in 0..limit {
        let count = count.clone();
        thread::spawn(move || count.fetch_add(1, Ordering::Relaxed)).join();
    }
    count.load(Ordering::Relaxed)
}

fn sum(numbers: &[u32]) -> u32 {
    let total = &AtomicU32::new(0);
    thread::scope(|scope| {
        for number in numbers {
            scope.spawn(move || total.fetch_add(*number, Ordering::Relaxed));
        }
    });
    total.load(Ordering::Relaxed)
}

fn main() -> u8 {
    sum(&[count_to(2), elsewhere(|| 40)]) as u8
}
