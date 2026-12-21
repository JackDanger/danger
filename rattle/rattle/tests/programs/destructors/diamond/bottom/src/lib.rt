// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![total]

use std::mem::forget;
use std::sync::atomic::{AtomicU32, Ordering};
use std::thread_local::{self, ThreadLocal};

/// One hexadecimal digit for each marker that was dropped.
#[derive(Clone)]
pub struct Log(pub &'static AtomicU32);

impl Copy for Log {}

pub struct Marker(pub u32, pub Log);

impl Drop for Marker {
    fn drop(&mut self) {
        let Marker(digit, Log(digits)) = *self;
        digits.store(digits.load(Ordering::Relaxed) % 0x1000_0000 * 16 + digit % 16, Ordering::Relaxed);
    }
}

#[thread_local]
pub static MARKER: ThreadLocal<Marker>;

pub fn touch(log: Log) {
    forget(replace_marker(Some(Marker(1, log))));
}

fn replace_marker(value: Option<Marker>) -> Option<Marker> {
    unsafe {
        thread_local::replace(&raw const MARKER, value, thread_local::destroy::<Marker>, thread_local::stage(&raw const MARKER))
    }
}
