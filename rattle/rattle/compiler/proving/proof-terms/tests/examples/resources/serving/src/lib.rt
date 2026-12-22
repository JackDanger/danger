// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Locks in functions that don't claim to end. Only what runs under a leveled one has to.

use std::sync::{Leveled, Mutex};
use std::thread;

#[total]
fn work() {}

fn wait() {
    loop {}
}

/// It says nothing of the level, so it is for a mutex with one or without.
pub fn serve(mutex: &Mutex<bool, Leveled>) {
    loop {
        let guard = mutex.lock();
        work();
        guard.unlock();
    }
}

pub fn with_a_level() {
    let mutex = Mutex::with_level(false);
    loop {
        let guard = mutex.lock();
        work();
        guard.unlock();
    }
}

pub fn with_no_level() {
    let mutex = Mutex::with_level(false);
    loop {
        let guard = mutex.lock();
        wait();
        guard.unlock();
    }
}

pub fn count_down(mutex: &Mutex<bool, Leveled>, from: u8) {
    loop {
        let guard = mutex.lock();
        let mut left = from;
        while left > 0 {
            work();
            left -= 1;
        }
        guard.unlock();
        wait();
    }
}

pub fn again(mutex: &Mutex<bool, Leveled>) {
    let mut guard = mutex.lock();
    *guard = true;
    guard.unlock();
    again(mutex);
}

/// Each closure takes its receiver in place.
pub fn on_two_threads(mutex: &Mutex<bool, Leveled>) {
    thread::join(
        || loop {
            let guard = mutex.lock();
            work();
            guard.unlock();
        },
        || mutex.lock().unlock(),
    );
}

/// Neither the call nor the drop has to end.
pub fn afterwards<T: Drop, F: FnOnce()>(mutex: Mutex<T, Leveled>, job: F)
    requires { F-FnOnce.pre job tt }
{
    let guard = mutex.lock();
    guard.unlock();
    job();
}
