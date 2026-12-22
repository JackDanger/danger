// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `realign` gives each item named `WIDE_` an alignment of 8 KiB, and each named `WIDEST_` a larger one.

use std::sync::atomic::{AtomicU32, Ordering};
use std::thread;

const WIDE: usize = 8192;

static WIDE_VALUE: u32 = 1;
static WIDEST_VALUE: u32 = 2;
static WIDEST_POINTER: &'static u32 = &WIDEST_VALUE;
static WIDEST_ZEROS: Option<AtomicU32> = None;

#[thread_local]
static FIRST: AtomicU32;

#[thread_local]
static WIDE_BEFORE: AtomicU32;

#[thread_local]
static WIDEST_LOCAL: AtomicU32;

#[thread_local]
static WIDEST_AGAIN: AtomicU32;

#[thread_local]
static WIDE_AFTER: AtomicU32;

#[thread_local]
static LAST: AtomicU32;

fn is_aligned<T>(item: &T, align: usize) -> bool {
    item as *const T as usize % align == 0
}

fn statics_work(widest: usize) -> bool {
    is_aligned(&WIDE_VALUE, WIDE)
        && is_aligned(WIDEST_POINTER, widest)
        && is_aligned(&WIDEST_POINTER, widest)
        && is_aligned(&WIDEST_ZEROS, widest)
        && WIDE_VALUE + *WIDEST_POINTER == 3
        && WIDEST_ZEROS.is_none()
}

/// Each local has to hold `old`, so none shares its bytes with an earlier one or another thread's.
fn locals_work(widest: usize, old: u32, new: u32) -> bool {
    let locals = unsafe {
        [
            (&FIRST, 4),
            (&WIDE_BEFORE, WIDE),
            (&WIDEST_LOCAL, widest),
            (&WIDEST_AGAIN, widest),
            (&WIDE_AFTER, WIDE),
            (&LAST, 4),
        ]
    };
    for (local, align) in locals {
        if !is_aligned(local, align) || local.swap(new, Ordering::Relaxed) != old {
            return false;
        }
    }
    true
}

/// Gives 0 if all is well. A thread may call it once.
pub fn run(widest: usize) -> u8 {
    if !statics_work(widest) || !locals_work(widest, 0, 1) {
        return 2;
    }

    // Stacks of different sizes leave different gaps before the thread locals.
    let mut pages = 16;
    while pages < 48 {
        let works = move || {
            locals_work(widest, 0, 2)
                && thread::spawn(move || locals_work(widest, 0, 3)).join()
                && locals_work(widest, 2, 4)
        };
        if !thread::spawn_with_stack(pages * 4096, works).join() {
            return 3;
        }
        pages += 1;
    }

    if locals_work(widest, 1, 5) { 0 } else { 4 }
}
