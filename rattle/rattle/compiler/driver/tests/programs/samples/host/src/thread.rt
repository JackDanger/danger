// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Threads that have to be joined.

use crate::alloc::{allocate, deallocate};
use crate::intrinsics::{self, wait, wake_all};
use core::operations::{atomic_load, atomic_store, heap_overflow, load, store};
use core::ptr::NonNull;

const STACK_BYTES: u64 = 1 << 20;

struct Job<F, T> {
    work: F,
    is_done: NonNull<u32>,
    result: NonNull<T>,
}

pub struct JoinHandle<T> {
    is_done: NonNull<u32>,
    result: NonNull<T>,
}

pub fn spawn<T: Send + 'static, F: FnOnce() -> T + Send + 'static>(work: F) -> JoinHandle<T> {
    let (is_done, result) = (allocate::<u32>(1), allocate::<T>(1));
    let job = allocate::<Job<F, T>>(1);
    unsafe {
        store(is_done.as_ptr(), 0);
        store(
            job.as_ptr(),
            Job {
                work,
                is_done,
                result,
            },
        );
        if !intrinsics::spawn(run::<T, F>, job.as_ptr(), STACK_BYTES) {
            heap_overflow();
        }
    }
    JoinHandle { is_done, result }
}

unsafe fn run<T, F: FnOnce() -> T>(job: *mut Job<F, T>) {
    unsafe {
        let Job {
            work,
            is_done,
            result,
        } = load(job);
        deallocate::<Job<F, T>>(intrinsics::retype(job), 1);
        store(result.as_ptr(), work());
        // The flag may be freed as soon as it is set, but waking reads no memory.
        atomic_store(is_done.as_ptr(), 1);
        wake_all(is_done.as_ptr());
    }
}

impl<T> JoinHandle<T> {
    pub fn join(self) -> T {
        let JoinHandle { is_done, result } = self;
        unsafe {
            while atomic_load(is_done.as_ptr()) == 0 {
                wait(is_done.as_ptr(), 0);
            }
            let value = load(result.as_ptr());
            deallocate(result, 1);
            deallocate(is_done, 1);
            value
        }
    }
}
