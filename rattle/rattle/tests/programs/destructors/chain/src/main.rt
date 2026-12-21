// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The order of destructors, in a chain across three crates and with a use that isn't declared.
//! This isn't proved.

use bottom::{Log, Marker};
use std::mem::forget;
use std::sync::atomic::{AtomicU32, Ordering};
use std::thread;
use std::thread_local::{self, ThreadLocal};

/// Its destructor logs a digit, and then calls back.
struct Hook(u32, fn(Log), Log);

impl Drop for Hook {
    fn drop(&mut self) {
        let Hook(digit, callback, log) = *self;
        note(log, digit);
        callback(log);
    }
}

#[thread_local(uses(THIRD))]
static FOURTH: ThreadLocal<Hook>;

fn replace_fourth(value: Option<Hook>) -> Option<Hook> {
    unsafe {
        thread_local::replace(&raw const FOURTH, value, thread_local::destroy::<Hook>, thread_local::stage(&raw const FOURTH))
    }
}

#[thread_local(uses(bottom::MARKER, left::MARKER, UNRELATED))]
static THIRD: ThreadLocal<Hook>;

fn replace_third(value: Option<Hook>) -> Option<Hook> {
    unsafe {
        thread_local::replace(&raw const THIRD, value, thread_local::destroy::<Hook>, thread_local::stage(&raw const THIRD))
    }
}

#[thread_local(uses(LAST))]
static UNRELATED: ThreadLocal<Hook>;

fn replace_unrelated(value: Option<Hook>) -> Option<Hook> {
    unsafe {
        thread_local::replace(&raw const UNRELATED, value, thread_local::destroy::<Hook>, thread_local::stage(&raw const UNRELATED))
    }
}

#[thread_local]
static LAST: ThreadLocal<Hook>;

fn replace_last(value: Option<Hook>) -> Option<Hook> {
    unsafe {
        thread_local::replace(&raw const LAST, value, thread_local::destroy::<Hook>, thread_local::stage(&raw const LAST))
    }
}

fn note(log: Log, digit: u32) {
    drop(Marker(digit, log));
}

fn uses_nothing(_: Log) {}

fn uses_fourth(log: Log) {
    forget(replace_fourth(Some(Hook(4, uses_nothing, log))));
}

fn uses_last(log: Log) {
    forget(replace_last(Some(Hook(0, uses_nothing, log))));
}

fn touch(which: u32, log: Log) {
    match which % 4 {
        0 => bottom::touch(log),
        1 => left::touch(log),
        2 => forget(replace_third(Some(Hook(3, uses_nothing, log)))),
        _ => forget(replace_fourth(Some(Hook(4, uses_nothing, log)))),
    }
}

/// The order's three digits, in base 4, say which are used first.
fn touch_chain(order: u32, log: Log) {
    for which in [order, order / 4, order / 16, 0, 1, 2, 3] {
        touch(which, log);
    }
}

fn touch_with_last(order: u32, log: Log) {
    if order == 0 {
        forget(replace_last(Some(Hook(0, uses_nothing, log))));
    }
    forget(replace_unrelated(Some(Hook(1, uses_last, log))));
    if order == 1 {
        forget(replace_last(Some(Hook(0, uses_nothing, log))));
    }
}

fn touch_too_late(_: u32, log: Log) {
    forget(replace_third(Some(Hook(3, uses_fourth, log))));
}

fn logged(work: fn(u32, Log), order: u32) -> u32 {
    let log = Log(Box::leak(Box::new(AtomicU32::new(0))));
    thread::join(move || work(order, log), || {});
    log.0.load(Ordering::Relaxed)
}

fn main() -> u8 {
    for order in 0..64 {
        if logged(touch_chain, order) != 0x4321 {
            return 1;
        }
    }

    // The third's destructor is the first to use the fourth, which is too late for it to be dropped.
    if logged(touch_too_late, 0) != 0x3 {
        return 2;
    }

    // A destructor may be the first to use one that it declares.
    for order in 0..3 {
        if logged(touch_with_last, order) != 0x10 {
            return 3;
        }
    }

    // A scoped thread runs them too, before its scope ends.
    let log = Log(Box::leak(Box::new(AtomicU32::new(0))));
    thread::scope(|scope| {
        scope.spawn(move || touch_with_last(0, log));
    });
    if log.0.load(Ordering::Relaxed) != 0x10 {
        return 4;
    }
    0
}
