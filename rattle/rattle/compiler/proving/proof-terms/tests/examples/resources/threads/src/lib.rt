// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Closures that meet a bound, on this thread or another.

use core::marker::Unconditional;
use std::thread;

pub fn on_any_thread<F: Fn() -> bool + Send + 'static>(work: &F) -> bool
    requires { F-Fn.pre work.now tt }
    ensures { F-Fn.post work.now tt result }
{
    work()
}

pub async fn later<F: Fn() + Unconditional + Send + 'static>(work: &F) {
    work()
}

pub fn apply<F: Fn(&mut bool)>(change: &F, flag: &mut bool)
    requires { F-Fn.pre change.now flag }
    ensures { F-Fn.post change.now flag tt }
{
    change(flag)
}

pub fn once<F: FnOnce(bool) -> bool>(work: F, flag: bool) -> bool
    requires { F-FnOnce.pre work flag }
    ensures { F-FnOnce.post work flag result }
{
    work(flag)
}

/// As a queue that runs its tasks later would.
pub fn keep<'a, F: FnOnce(&&'a bool) + Drop + Send + 'a>(flag: &'a bool, task: F)
    requires { F-FnOnce.pre task (record { now = flag }) }
{
    task(&flag)
}

pub fn keep_writing<'a, T: Drop + Send>(flag: &'a bool, place: &'a mut bool, value: T)
where
    T: 'a,
{
    keep(flag, move |it| {
        *place = **it;
        drop(value);
    })
}

pub fn choose<'a>(mut chosen: &'a bool, other: &'a bool) {
    let mut switch = || chosen = other;
    switch();
}

pub fn forever() -> bool {
    on_any_thread(&|| true)
}

pub async fn idle() {
    later(&|| {}).await
}

/// Each thread writes one of the caller's variables.
pub fn set_both(left: &mut u8, right: &mut u8)
    ensures { (left.new ≡ 1) × (right.new ≡ 2) }
{
    thread::join(
        move ||
            ensures { left.new ≡ 1 }
        {
            *left = 1;
        },
        move ||
            ensures { right.new ≡ 2 }
        {
            *right = 2;
        },
    );
}

pub fn read_twice(shared: u8) -> (u8, u8)
    total_if { 2 < this-call.lock_limit }
    ensures { result ≡ (shared, shared) }
{
    thread::join(
        ||
            ensures { result ≡ shared.now }
        {
            shared
        },
        ||
            ensures { result ≡ shared.now }
        {
            shared
        },
    )
}
