// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A thread sleeps on a `Condvar`, and runs closures that borrow from scopes which it outlives.
#![dialect(Rust)]

use std::lang::rust::native::sync::{Arc, Condvar, Mutex};
use std::lang::rust::native::thread::{self, Deferred};

struct Inbox {
    work: Vec<Deferred>,
    is_closed: bool,
}

struct Shared {
    inbox: Mutex<Inbox>,
    changed: Condvar,
}

fn next(shared: &Shared) -> Option<Deferred> {
    let mut inbox = shared.inbox.lock();
    while inbox.work.is_empty() && !inbox.is_closed {
        inbox = shared.changed.wait(inbox);
    }
    inbox.work.pop()
}

fn serve(shared: &Shared) {
    while let Some(work) = next(shared) {
        work.run();
    }
}

fn add_on_worker(shared: &Shared, total: &mut u32, amount: u32) {
    thread::scope(move |scope| {
        if let Ok(work) = scope.defer(move || *total += amount) {
            shared.inbox.lock().work.push(work);
            shared.changed.notify_all();
        }
    });
}

fn set_by_drop(flag: &mut bool) {
    thread::scope(move |scope| drop(scope.defer(move || *flag = true)));
}

fn main() {
    let inbox = Mutex::new(Inbox { work: Vec::new(), is_closed: false });
    let shared = Arc::new(Shared { inbox, changed: Condvar::new() });
    let theirs = Arc::clone(&shared);
    let worker = thread::spawn(move || serve(&theirs));

    let mut total = 0;
    for amount in 1..21 {
        add_on_worker(&shared, &mut total, amount);
        assert!(total == amount * (amount + 1) / 2);
    }

    let mut has_run = false;
    set_by_drop(&mut has_run);
    assert!(has_run);

    shared.inbox.lock().is_closed = true;
    shared.changed.notify_all();
    worker.join();
}
