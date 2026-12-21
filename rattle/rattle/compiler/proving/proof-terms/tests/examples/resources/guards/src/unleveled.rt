// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The guard of a lock with no level may go anywhere.

use std::sync::{Leveled, Mutex, MutexGuard};

pub fn given_away(mutex: &Mutex<u8, Leveled>, other: &Mutex<u8, Leveled>, twice: bool)
    requires { mutex.now ≡ None }
{
    *other.lock() = 1;
    drop(mutex.lock());
    if twice {
        drop(mutex.lock());
    }
}

pub fn pausing(mutex: &Mutex<u8, Leveled>)
    requires { mutex.now ≡ None }
{
    let mut guard = mutex.lock();
    while *guard < 3 {
        drop(guard);
        guard = mutex.lock();
    }
}

pub fn returned<'a>(mutex: &'a Mutex<u8, Leveled>, other: &Mutex<u8, Leveled>) -> MutexGuard<'a, u8>
    requires { mutex.now ≡ None }
{
    let guard = mutex.lock();
    *other.lock() = *guard;
    guard
}

pub fn received(mutex: &Mutex<u8, Leveled>, guard: MutexGuard<'_, u8>) {
    *mutex.lock() = *guard;
}

pub async fn in_a_future(mutex: &Mutex<u8, Leveled>)
    requires { mutex.now ≡ None }
{
    *mutex.lock() = 1;
}

pub trait Job {
    fn run(&self);
}

#[total]
fn prepare() {}

pub fn with_a_dyn(mutex: &Mutex<u8, Leveled>, job: &dyn Job, locks: bool)
    requires { mutex.now ≡ None }
    total_if { locks ≡ false }
{
    if locks {
        let guard = mutex.lock();
        prepare();
        job.run();
        guard.unlock();
    }
}
