// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A detached thread's result is dropped once, whenever its handle goes.
#![dialect(Rust)]

use std::lang::rust::native::thread::{sleep, spawn};
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::time::Duration;

static STAGE: AtomicUsize = AtomicUsize::new(0);
static DROPS: AtomicUsize = AtomicUsize::new(0);

thread_local! {
    static SLOW: Slow = Slow;
}

struct Counted;

impl Drop for Counted {
    fn drop(&mut self) {
        DROPS.fetch_add(1, SeqCst);
    }
}

struct Slow;

impl Drop for Slow {
    fn drop(&mut self) {
        STAGE.store(2, SeqCst);
        sleep(Duration::from_millis(20));
    }
}

fn wait(number: &AtomicUsize, least: usize) {
    while number.load(SeqCst) < least {}
}

fn main() {
    drop(spawn(|| {
        wait(&STAGE, 1);
        Counted
    }));
    STAGE.store(1, SeqCst);
    wait(&DROPS, 1);
    println!("before it returns");

    let handle = spawn(|| SLOW.with(|_| Counted));
    wait(&STAGE, 2);
    drop(handle);
    wait(&DROPS, 2);
    println!("during its destructors");

    let handle = spawn(|| Counted);
    sleep(Duration::from_millis(20));
    drop(handle);
    wait(&DROPS, 3);
    println!("after it ends");

    drop(spawn(|| Counted).join());
    println!("{} drops", DROPS.load(SeqCst));
}
