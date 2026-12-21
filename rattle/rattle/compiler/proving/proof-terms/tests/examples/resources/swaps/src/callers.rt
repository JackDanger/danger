// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call that is given a guard pays its debt.

use crate::{pay_after, pay_under, set_and_drop, set_and_pay, wait};
use std::sync::{Leveled, Mutex};

pub fn by_helper(mutex: &Mutex<u8, Leveled>) {
    set_and_drop(mutex.lock(), true);
}

pub fn with_result(outer: &Mutex<u8, Leveled>, inner: &Mutex<u8, Leveled>) -> u8
    requires { (outer.now ≡ Some 1) × (inner.now ≡ Some 0) }
    ensures { result ≡ 7 }
    total_if { 2 < this-call.lock_limit }
{
    pay_under(outer.lock(), inner)
}

pub fn oldest_first<T>(outer: &Mutex<T, Leveled>, inner: &Mutex<u8, Leveled>) -> u8
    requires { (outer.now ≡ Some 2) × (inner.now ≡ Some 1) }
    ensures { result ≡ 1 }
{
    let (mut flag, first) = (0, outer.lock());
    let _second = inner.lock();
    set_and_pay(first, &mut flag);
    flag
}

pub fn with_closure(mutex: &Mutex<u8, Leveled>) {
    let work = pay_after(mutex.lock(), || total_if { ⊤ } {});
    work()
}

/// It needn't end, so it starts with no debts.
pub fn once(mutex: &Mutex<u8, Leveled>)
    requires { mutex.now ≡ Some 1 }
{
    let mut guard = mutex.lock();
    if *guard == 0 {
        guard = wait(guard, mutex);
    }
    wait(guard, mutex).unlock();
}

pub fn each_turn(outer: &Mutex<u8, Leveled>, mutex: &Mutex<u8, Leveled>, mut left: u8)
    requires { (outer.now ≡ Some 3) × (mutex.now ≡ Some 1) }
    total_if { 4 < this-call.lock_limit }
    panics_only_if { ⊥ }
{
    let _outer = outer.lock();
    let mut guard = mutex.lock();
    while left > 0 && *guard == 0 {
        guard = wait(guard, mutex);
        left -= 1;
    }
    guard.unlock();
}

pub fn on_some_turns(mutex: &Mutex<u8, Leveled>, mut left: u8)
    requires { mutex.now ≡ Some 1 }
    total_if { 2 < this-call.lock_limit }
{
    let mut guard = mutex.lock();
    *guard = 0;
    while left > 0 {
        if left == 5 {
            guard.unlock();
            guard = mutex.lock();
        }
        *guard = left;
        left -= 1;
    }
}
