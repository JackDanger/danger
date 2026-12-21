// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `unlock()` also takes a guard that has no debt.

use std::sync::{Leveled, Mutex, MutexGuard};

pub fn at_once(mutex: &Mutex<u8>) {
    mutex.lock().unlock()
}

pub fn pausing(mutex: &Mutex<u8>, early: bool) {
    let mut guard = mutex.lock();
    while *guard < 3 {
        guard.unlock();
        guard = mutex.lock();
    }
    if early {
        guard.unlock();
    }
}

pub fn under_another(mutex: &Mutex<u8>, other: &Mutex<u8, Leveled>) {
    let first = mutex.lock();
    let second = other.lock();
    first.unlock();
    second.unlock()
}

pub fn received<T>(guard: MutexGuard<'_, T>) {
    guard.unlock()
}

#[total]
pub fn received_when_total(guard: MutexGuard<'_, u8>)
    requires { guard.debt.is_owed ≡ false }
{
    guard.unlock()
}
