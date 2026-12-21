// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A destructor starts a thread that nobody joins.

#![total]

use std::alloc::Global;
use std::sync::atomic::{AtomicU32, Ordering};
use std::thread;
use std::thread_local::{self, ThreadLocal};

#[derive(Clone)]
struct Log(&'static AtomicU32);

impl Copy for Log {}

struct Baton(u32, Log);

#[thread_local(uses(Global))]
static BATON: ThreadLocal<Baton>;

impl Drop for Baton {
    fn drop(&mut self) {
        let Baton(step, log) = *self;
        thread::spawn_detached(move || report(log, step));
    }
}

fn report(log: Log, step: u32) {
    log.0.store(step, Ordering::Relaxed);
}

fn hold(log: Log) {
    let _ = replace_baton(Some(Baton(100, log)));
}

fn replace_baton(baton: Option<Baton>) -> Option<Baton> {
    unsafe {
        thread_local::replace(&raw const BATON, baton, thread_local::destroy::<Baton>, thread_local::stage(&raw const BATON))
    }
}

/// Gives 100 if it hears from that thread before it gives up.
fn watch(log: Log) -> u8
    total_if { 2 < this-call.lock_limit }
{
    thread::join(move || hold(log), || {});

    let mut tries: u32 = 4_000_000_000;
    while tries != 0 {
        if log.0.load(Ordering::Relaxed) >= 100 {
            return 100;
        }
        tries -= 1;
    }
    0
}

fn main() -> u8 {
    watch(Log(Box::leak(Box::new(AtomicU32::new(0)))))
}
