// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statics with a cell that another crate borrows.

#![dialect(Rust)]

use std::sync::Mutex;
use std::sync::atomic::{AtomicU32, Ordering};

pub static CALLS: AtomicU32 = AtomicU32::new(1);

pub static LOG: Mutex<String> = Mutex::new(String::new());

/// No other crate sees its field.
pub struct Counter(AtomicU32);

pub static ERRORS: Counter = Counter(AtomicU32::new(0));

impl Counter {
    pub fn add(&self) {
        CALLS.fetch_add(1, Ordering::Relaxed);
        self.0.fetch_add(1, Ordering::Relaxed);
    }
}

/// Only an impl's constant names it.
static SPARE: AtomicU32 = AtomicU32::new(0);

pub trait Counted {
    const COUNT: &'static AtomicU32;
}

impl Counted for Counter {
    const COUNT: &'static AtomicU32 = &SPARE;
}
