// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the program beside this calls.

use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering::Relaxed;

static LIVE: AtomicUsize = AtomicUsize::new(0);

pub struct Counted(u32);

impl Counted {
    pub fn new(value: u32) -> Self {
        LIVE.fetch_add(1, Relaxed);
        Counted(value)
    }

    pub fn get(&self) -> &u32 {
        &self.0
    }

    pub fn absorb(&mut self, other: Counted) {
        self.0 += other.0;
    }
}

impl Drop for Counted {
    fn drop(&mut self) {
        LIVE.fetch_sub(1, Relaxed);
    }
}

pub fn live() -> usize {
    LIVE.load(Relaxed)
}

pub fn negate(value: i8, flag: &mut bool) -> i8 {
    *flag = !*flag;
    -value
}

pub fn reverse(values: &mut [u16]) {
    values.reverse();
}

/// The slice's address takes the last register, and its length goes on the stack.
pub fn spill(a: u8, b: i16, c: u32, d: i64, e: usize, split: &[u8], x: f32, last: i8, y: f64) -> bool {
    (a, b, c, d, e, split, x, last, y) == (1, -2, 3, -4, 5, &[6, 7][..], 8.5, -9, 10.5)
}

pub fn catches_panic() -> bool {
    std::panic::catch_unwind(|| std::panic::resume_unwind(Box::new(()))).is_err()
}
