// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A program with its own allocator, which has a thread local with a destructor.

#![total]

use access::thread_local;
use bump::PerThread;
use core::alloc::{AllocError, Allocator};
use std::alloc::Global;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

#[global_allocator]
static HEAP: Noting = Noting(PerThread, AtomicUsize::new(0));

/// It notes each thread's latest request, counts all requests, and takes nothing back.
struct Noting(PerThread, AtomicUsize);

impl Noting {
    fn inner(&self) -> &PerThread {
        self.1.fetch_add(1, Ordering::Relaxed);
        &self.0
    }
}

unsafe impl Allocator for Noting {
    ghost heap = { λ _. specs.the_heap };
    ghost Extra = { specs.Extra };

    fn allocate(&self, size: usize, align: usize) -> Result<*mut u8, AllocError> {
        note(size);
        self.inner().allocate(size, align)
    }

    unsafe fn deallocate(&self, _block: *mut u8, size: usize, _align: usize) {
        note(size);
    }

    fn allocate_zeroed(&self, size: usize, align: usize) -> Result<*mut u8, AllocError> {
        note(size);
        self.inner().allocate_zeroed(size, align)
    }
}

thread_local! {
    static LATEST: usize = 0;

    #[uses(Global)]
    static KEPT: Option<Box<u8>> = None;
}

fn note(size: usize) {
    LATEST.replace(size);
}

fn keep() {
    KEPT.replace(Some(Box::new(1)));
}

fn main() -> u8 {
    thread::join(|| keep(), || keep());
    let _bytes = Box::new([0u8; 7]);
    (LATEST.replace(0) % 256) as u8
}
