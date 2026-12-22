// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::thread;

fn main() {
    let (me, step) = (thread::current(), AtomicUsize::new(0));
    thread::scope(|scope| {
        scope.spawn(|| {
            println!("{} {:?}", thread::current().id() == me.id(), thread::current().name());
            step.store(1, SeqCst);
            me.unpark();
        });
        while step.load(SeqCst) == 0 {
            thread::park();
        }
    });

    // An earlier `unpark` counts.
    me.unpark();
    thread::park();
    println!("{}", thread::current().id() == me.id());
}
