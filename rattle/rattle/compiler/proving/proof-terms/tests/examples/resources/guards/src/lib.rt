// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Dropping a guard releases its lock. A function that requires nothing is proved for every level.

mod branches;
mod calls;
mod loops;
mod plain;
mod unleveled;

use std::sync::{Leveled, Mutex};

pub fn touch(mutex: &Mutex<u8, Leveled>)
    total_if { specs.MayLock mutex.now this-call.lock_limit }
{
    let _guard = mutex.lock();
}

pub fn temporary(mutex: &Mutex<u8, Leveled>) {
    *mutex.lock() = 1;
}

pub fn exchange<T>(mutex: &Mutex<T, Leveled>, value: T) -> T {
    std::mem::replace(&mut *mutex.lock(), value)
}

pub fn leave_early(mutex: &Mutex<u8, Leveled>, value: Option<u8>) -> Option<u8> {
    let mut guard = mutex.lock();
    if *guard == 0 {
        return None;
    }
    *guard = value?;
    Some(*guard)
}

pub fn each_turn(mutex: &Mutex<u8, Leveled>) {
    while *mutex.lock() < 9 {
        let mut guard = mutex.lock();
        match *guard {
            0 => break,
            1 => continue,
            _ => *guard = 0,
        }
    }
}

pub fn hand_over_hand(outer: &Mutex<u8, Leveled>, inner: &Mutex<u8, Leveled>)
    requires { (outer.now ≡ Some 5) × (inner.now ≡ Some 3) }
{
    let mut guard = outer.lock();
    *guard = 1;
    guard = inner.lock();
    *guard = 2;
}

pub fn oldest_first(outer: &Mutex<u8, Leveled>, inner: &Mutex<u8, Leveled>)
    requires { (outer.now ≡ Some 5) × (inner.now ≡ Some 3) }
{
    let first = outer.lock();
    let _second = inner.lock();
    first.unlock();
}
