// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A thread sleeps until a value is put in a mutex that has a level. Putting it there is total.

use std::sync::{Arc, Condvar, Leveled, Mutex};
use std::thread;

fn send(slot: &Mutex<u8, Leveled>, changed: &Condvar, value: u8)
    total_if { specs.MayLock slot.now this-call.lock_limit }
    panics_only_if { ⊥ }
{
    let mut guard = slot.lock();
    *guard = value;
    changed.notify_all();
    guard.unlock();
}

fn receive(slot: &Mutex<u8, Leveled>, changed: &Condvar) -> u8
    ensures { ¬ (result ≡ 0) }
    panics_only_if { ⊥ }
{
    loop {
        let guard = slot.lock();
        let value = *guard;
        let listener = changed.listen();
        guard.unlock();

        if value != 0 {
            return value;
        }
        listener.wait();
    }
}

fn main() -> u8 {
    let shared = Arc::new((Mutex::with_level(0u8), Condvar::new()));
    let theirs = shared.clone();
    thread::spawn_detached(move || send(&theirs.0, &theirs.1, 7));
    receive(&shared.0, &shared.1)
}
