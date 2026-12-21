// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statics that hold a cell. Their author proves only their invariants.

use core::sync::atomic::{AtomicU32, AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock};

pub fn next_id() -> usize {
    static NEXT: AtomicUsize = AtomicUsize::new(1);
    NEXT.fetch_add(1, Ordering::Relaxed)
}

struct Histogram {
    width: u32,
    label: (char, Option<i64>),
    counts: [AtomicU32; 64],
}

const ZERO: AtomicU32 = AtomicU32::new(0);

static SIZES: Histogram = Histogram {
    width: 16,
    label: ('é', Some(-1)),
    counts: [ZERO; 64],
};

/// Goals know whatever isn't in a cell.
pub fn count(size: u32) -> u32
    ensures { result ≡ size / 16 }
{
    SIZES.counts[1].fetch_add(1, Ordering::SeqCst);
    size / SIZES.width
}

static NAME: OnceLock<String> = OnceLock::new();

pub fn name() -> Option<&'static String> {
    NAME.get()
}

pub struct Digit {
    value: usize,
    ghost is_small: { value < 10 },
}

static LAST: Mutex<Digit> = Mutex::new(Digit { value: 7 });

pub fn last() -> usize
    ensures { result < 10 }
{
    LAST.lock().value
}

/// These repeats are too long to write out.
static BUFFER: Mutex<[u8; 1 << 20]> = Mutex::new([0; 1 << 20]);

static PAGES: [Mutex<[u8; 4096]>; 256] = [const { Mutex::new([0; 4096]) }; 256];

pub fn copy_a_byte(page: u8) {
    let byte = BUFFER.lock()[5];
    PAGES[page as usize].lock()[0] = byte;
}
