// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Threads share statics, and nothing is proved by hand.

#![dialect(Rust)]

use std::process::ExitCode;
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};
use std::lang::rust::native::sync::{Mutex, Once, OnceLock};
use std::lang::rust::native::thread;

static TOTAL: AtomicU8 = AtomicU8::new(28);
static CALLS: Mutex<u8> = Mutex::new(0);
static IS_DONE: AtomicBool = AtomicBool::new(false);
static START: Once = Once::new();
static NAME: OnceLock<String> = OnceLock::new();

fn work() {
    START.call_once(|| {
        TOTAL.fetch_add(2, Ordering::SeqCst);
    });
    let name = NAME.get_or_init(|| String::from("three"));
    TOTAL.fetch_add(name.len() as u8, Ordering::SeqCst);
    *CALLS.lock() += 1;
    IS_DONE.store(true, Ordering::SeqCst);
}

fn main() -> ExitCode {
    let other = thread::spawn(|| work());
    work();
    other.join();

    assert!(IS_DONE.load(Ordering::SeqCst));
    let calls = *CALLS.lock();
    ExitCode::from(TOTAL.load(Ordering::SeqCst) + calls)
}
