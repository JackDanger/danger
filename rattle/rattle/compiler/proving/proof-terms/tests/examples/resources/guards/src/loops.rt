// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop under a lock has to end only if the lock has a level.

use std::sync::{Leveled, Mutex};

pub fn forever(mutex: &Mutex<u8, Leveled>, stays: bool)
    requires { mutex.now ≡ None }
{
    let guard = mutex.lock();
    while stays {}
    guard.unlock();
}

#[unconfined]
pub fn printing(mutex: &Mutex<u8, Leveled>)
    requires { mutex.now ≡ None }
{
    let mut guard = mutex.lock();
    while *guard < 9 {
        *guard = 9;
        println!("{}", *guard);
    }
}

/// It gives an invariant, and no measure.
pub fn last_small(mutex: &Mutex<u8, Leveled>) -> u8
    requires { mutex.now ≡ None }
    ensures { result < 9 }
{
    let (guard, mut last) = (mutex.lock(), 0);
    while *guard != 0 {
        last = 8;
    }
    last
}

/// It gives a measure, and no invariant. The outer loop is under no lock.
pub fn pause_often<T>(mutex: &Mutex<T, Leveled>) {
    loop {
        let _guard = mutex.lock();
        let mut left: u8 = 9;
        while left > 0 {
            left -= 1;
        }
    }
}

/// A loop that changes a guard has to keep its debt.
pub fn count_down(mutex: &Mutex<u8, Leveled>, mut left: u8) {
    let mut guard = mutex.lock();
    while left > 0 {
        left -= 1;
        *guard = left;
    }
}
