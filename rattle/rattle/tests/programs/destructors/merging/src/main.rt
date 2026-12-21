// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each thread keeps a count, and its destructor adds that to a shared total, under a `Mutex` at level 0.

#![total]

use std::sync::{Leveled, Mutex};
use std::thread;
use std::thread_local::{self, ThreadLocal};

#[derive(Clone)]
struct Total {
    lock: &'static Mutex<u32, Leveled>,
    ghost has_level: { lock.now ≡ specs.its_level },
}

impl Copy for Total {}

struct Count(u32, Total);

#[thread_local]
static COUNT: ThreadLocal<Count>;

impl Drop for Count {
    fn drop(&mut self)
        total_if { specs.MayLock specs.its_level this-call.lock_limit }
    {
        add(self.1, self.0);
    }
}

fn add(total: Total, count: u32) -> u32
    total_if { specs.MayLock specs.its_level this-call.lock_limit }
{
    let mut guard = total.lock.lock();
    let sum = *guard % 100 + count % 100;
    *guard = sum;
    guard.unlock();
    sum
}

fn set_count(count: u32, total: Total)
    total_if { specs.MayLock specs.its_level this-call.lock_limit }
{
    let _ = replace_count(Some(Count(count, total)));
}

fn replace_count(count: Option<Count>) -> Option<Count> {
    unsafe {
        thread_local::replace(&raw const COUNT, count, thread_local::destroy::<Count>, thread_local::stage(&raw const COUNT))
    }
}

fn on_two_threads(total: Total) -> u8
    total_if { 2 < this-call.lock_limit }
{
    thread::join(move || total_if { specs.MayLock specs.its_level this-call.lock_limit } { set_count(12, total) }, || {});
    thread::join(move || total_if { specs.MayLock specs.its_level this-call.lock_limit } { set_count(30, total) }, || {});
    (add(total, 0) % 256) as u8
}

fn main() -> u8 {
    on_two_threads(Total { lock: Box::leak(Box::new(Mutex::with_level(0))) })
}
