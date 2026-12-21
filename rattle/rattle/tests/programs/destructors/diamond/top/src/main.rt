// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Four crates in a diamond, each with a thread local of the same type. The status is 0 if each is dropped
//! before those that it uses, in every order of first use. The proof is only that this ends.

#![total]

use bottom::{Log, Marker};
use std::mem::forget;
use std::sync::atomic::{AtomicU32, Ordering};
use std::thread;
use std::thread_local::{self, ThreadLocal};

#[thread_local(uses(left::MARKER, right::MARKER))]
static MARKER: ThreadLocal<Marker>;

fn touch(log: Log) {
    forget(replace_marker(Some(Marker(3, log))));
}

fn replace_marker(value: Option<Marker>) -> Option<Marker> {
    unsafe {
        thread_local::replace(&raw const MARKER, value, thread_local::destroy::<Marker>, thread_local::stage(&raw const MARKER))
    }
}

fn touch_one(which: u32, log: Log) {
    match which % 4 {
        0 => bottom::touch(log),
        1 => left::touch(log),
        2 => right::touch(log),
        _ => touch(log),
    }
}

/// The order's three digits, in base 4, say which are used first.
fn touch_all(order: u32, log: Log) {
    touch_one(order, log);
    touch_one(order / 4, log);
    touch_one(order / 16, log);

    bottom::touch(log);
    left::touch(log);
    right::touch(log);
    touch(log);
}

fn is_in_order(order: u32, log: Log) -> bool
    total_if { 2 < this-call.lock_limit }
{
    thread::join(move || touch_all(order, log), || {});
    log.0.swap(0, Ordering::Relaxed) == 0x3221
}

fn check(log: Log) -> u8
    total_if { 2 < this-call.lock_limit }
{
    let mut orders: u32 = 64;
    while orders > 0 {
        orders -= 1;
        if !is_in_order(orders, log) {
            return 1;
        }
    }
    0
}

fn main() -> u8 {
    check(Log(Box::leak(Box::new(AtomicU32::new(0)))))
}
