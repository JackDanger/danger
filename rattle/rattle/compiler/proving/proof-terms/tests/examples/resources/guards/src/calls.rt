// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls and drops under a lock. Each has to end only if that lock has a level.

use std::sync::{Leveled, Mutex};

pub fn set_all(all: &Mutex<Vec<u8>, Leveled>, new: Vec<u8>) {
    *all.lock() = new;
}

pub fn set_boxed(boxed: &Mutex<Box<u8>, Leveled>, new: Box<u8>) {
    *boxed.lock() = new;
}

pub fn forget_all(all: &Mutex<Option<Vec<Box<u8>>>>) {
    *all.lock() = None;
}

pub fn copy_all(all: &Mutex<Vec<u8>, Leveled>) -> Vec<u8> {
    all.lock().push(1);
    all.lock().clone()
}

/// Nothing says that a `T`'s drop ends.
pub fn set_any<T: Drop>(mutex: &Mutex<T, Leveled>, new: T)
    requires { mutex.now ≡ None }
{
    *mutex.lock() = new;
}

fn touch(mutex: &Mutex<bool, Leveled>)
    total_if { specs.MayLock mutex.now this-call.lock_limit }
{
    let _guard = mutex.lock();
}

/// The callee's lock limit is the outer lock's level, whatever this function's own is.
pub fn touch_lower(outer: &Mutex<bool, Leveled>, inner: &Mutex<bool, Leveled>)
    requires { (outer.now ≡ Some 5) × (inner.now ≡ Some 3) }
{
    let _guard = outer.lock();
    touch(inner);
}

pub fn touch_any(outer: &Mutex<bool, Leveled>, inner: &Mutex<bool, Leveled>)
    requires { outer.now ≡ None }
{
    let _guard = outer.lock();
    touch(inner);
    let _second = inner.lock();
}

pub trait Job {
    fn run(&self) -> &u8;
}

pub fn hide<J: Job + 'static>(mutex: &Mutex<bool, Leveled>, job: &J)
    requires { mutex.now ≡ None }
{
    let _guard = mutex.lock();
    let hidden: &dyn Job = job;
    hidden.run();
}
