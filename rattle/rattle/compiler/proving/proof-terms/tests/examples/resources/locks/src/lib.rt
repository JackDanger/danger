// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Locks with a level, taken one inside another, in a loop and around one, and locks with none.

use std::sync::{Leveled, Mutex, MutexGuard};

pub fn touch(mutex: &Mutex<bool, Leveled>)
    total_if { specs.MayLock mutex.now this-call.lock_limit }
{
    let guard = mutex.lock();
    guard.unlock();
}

pub fn copy_across(from: &Mutex<bool, Leveled>, to: &Mutex<bool, Leveled>)
    requires { specs.MayLock to.now (specs.limit_under from.now) }
    total_if { specs.MayLock from.now this-call.lock_limit }
{
    let outer = from.lock();
    let mut inner = to.lock();
    *inner = *outer;
    inner.unlock();
    outer.unlock();
}

pub fn three(a: &Mutex<bool, Leveled>, b: &Mutex<bool, Leveled>, c: &Mutex<bool, Leveled>)
    requires { (a.now ≡ Some 5) × (b.now ≡ Some 3) × (c.now ≡ Some 1) }
    total_if { 7 < this-call.lock_limit }
{
    let first = a.lock();
    let second = b.lock();
    let third = c.lock();
    third.unlock();
    second.unlock();
    first.unlock();
}

pub fn touch_often(mutex: &Mutex<bool, Leveled>, mut times: u8)
    total_if { specs.MayLock mutex.now this-call.lock_limit }
{
    while times > 0 {
        let guard = mutex.lock();
        times = less(times);
        guard.unlock();
        touch(mutex);
    }
}

pub fn count_down(mutex: &Mutex<bool, Leveled>, mut left: u8)
    total_if { specs.MayLock mutex.now this-call.lock_limit }
{
    let guard = mutex.lock();
    while left > 0 {
        left -= 1;
    }
    guard.unlock();
}

fn less(n: u8) -> u8
    requires { 0 < n }
    ensures { result < n }
    total_if { 0 < n }
    panics_only_if { ⊥ }
{
    n - 1
}

pub fn serve(mutex: &Mutex<bool, Leveled>) {
    loop {
        touch(mutex);
    }
}

pub fn endless<F: Fn()>(mutex: &Mutex<bool, Leveled>, work: &F)
    requires { (mutex.now ≡ None) × F-Fn.pre work.now tt }
{
    loop {
        let _guard = mutex.lock();
        work();
    }
}

pub fn kept<'a>(mutex: &'a Mutex<bool, Leveled>) -> MutexGuard<'a, bool>
    requires { mutex.now ≡ None }
{
    mutex.lock()
}

pub fn sometimes(mutex: &Mutex<bool, Leveled>, go: bool)
    requires { mutex.now ≡ None }
    total_if { go ≡ false }
{
    if go {
        let _guard = mutex.lock();
    }
}
