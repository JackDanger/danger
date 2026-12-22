// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `join` waits for every thread local to be dropped, and dropping a handle waits for none.

#![dialect(Rust)]

use core::alloc::{AllocError, Allocator};
use std::alloc::Heap;
use std::lang::rust::native;
use std::sync::atomic::{AtomicU32, Ordering::SeqCst};
use std::time::Duration;
use std::{mem, thread};

static DROPS: AtomicU32 = AtomicU32::new(0);

struct Slow;

impl Drop for Slow {
    fn drop(&mut self) {
        thread::sleep(Duration::from_millis(20));
        DROPS.fetch_add(1, SeqCst);
    }
}

static TURN: AtomicU32 = AtomicU32::new(0);

fn wait_for(turn: u32) {
    while TURN.load(SeqCst) < turn {
        thread::yield_now();
    }
}

/// Its drop takes this turn, and waits for the next.
struct Gate(u32);

impl Drop for Gate {
    fn drop(&mut self) {
        TURN.store(self.0, SeqCst);
        wait_for(self.0 + 1);
    }
}

// They use no other thread local, so they are among the last to be dropped.
access::thread_local! {
    static SLOW: Option<Slow> = None;
    static FREEING: Option<Slow> = None;
    static GATE: Option<Gate> = None;
}

#[global_allocator]
static HEAP: Own = Own(Heap);

struct Own(Heap);

unsafe impl Allocator for Own {
    fn allocate(&self, size: usize, align: usize) -> Result<*mut u8, AllocError> {
        self.0.allocate(size, align)
    }

    /// A thread's first step is to free what it was given, so this thread local is its first.
    unsafe fn deallocate(&self, block: *mut u8, size: usize, align: usize) {
        mem::forget(FREEING.replace(Some(Slow)));
        unsafe { self.0.deallocate(block, size, align) }
    }
}

fn main() {
    thread::spawn(|| SLOW.replace(Some(Slow))).join().unwrap();
    println!("{}", DROPS.load(SeqCst));
    thread::scope(|scope| {
        scope.spawn(|| SLOW.replace(Some(Slow))).join().unwrap();
        println!("{}", DROPS.load(SeqCst));
    });

    for turn in [1, 3] {
        let handle = thread::spawn(move || GATE.replace(Some(Gate(turn))));
        wait_for(turn);
        drop(handle);
        TURN.store(turn + 1, SeqCst);
    }
    thread::scope(|scope| {
        let handle = scope.spawn(|| GATE.replace(Some(Gate(5))));
        wait_for(5);
        drop(handle);
        TURN.store(6, SeqCst);
    });
    native::thread::scope(|scope| {
        let handle = scope.spawn(|| GATE.replace(Some(Gate(7))));
        wait_for(7);
        drop(handle);
        TURN.store(8, SeqCst);
    });
    println!("{}", TURN.load(SeqCst));
}
