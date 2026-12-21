// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Branches that change which locks are held.

use std::sync::{Leveled, Mutex};

pub fn maybe_released(mutex: &Mutex<u8, Leveled>, early: bool, later: bool) {
    let mut guard = mutex.lock();
    *guard = 1;
    if early {
        guard.unlock();
    } else if later {
        guard.unlock();
    }
}

pub fn maybe_taken(mutex: &Mutex<u8, Leveled>, wanted: bool) {
    let _guard;
    if wanted {
        _guard = mutex.lock();
    }
}

pub fn taken_again(mutex: &Mutex<u8, Leveled>, pause: bool) {
    let mut guard = mutex.lock();
    if pause {
        guard.unlock();
        guard = mutex.lock();
    }
    *guard = 1;
}

pub fn either(left: &Mutex<u8, Leveled>, right: &Mutex<u8, Leveled>, is_left: bool) {
    let mut guard = if is_left { left.lock() } else { right.lock() };
    *guard = 1;
}

pub fn optional(mutex: &Mutex<u8, Leveled>, wanted: bool) {
    let held = if wanted { Some(mutex.lock()) } else { None };
    if let Some(guard) = held {
        guard.unlock();
    }
}

pub fn maybe_outer_first(outer: &Mutex<u8, Leveled>, inner: &Mutex<u8, Leveled>, is_alone: bool)
    requires { (outer.now ≡ Some 5) × (inner.now ≡ Some 3) }
{
    let _first;
    let last;
    if is_alone {
        last = inner.lock();
    } else {
        _first = outer.lock();
        last = inner.lock();
    }
    last.unlock();
}

pub fn backs_off(outer: &Mutex<u8, Leveled>, inner: &Mutex<u8, Leveled>, needs_both: bool)
    requires { (outer.now ≡ Some 5) × (inner.now ≡ Some 3) }
{
    let _first;
    let mut last = inner.lock();
    if needs_both {
        last.unlock();
        _first = outer.lock();
        last = inner.lock();
    }
    *last = 1;
}
