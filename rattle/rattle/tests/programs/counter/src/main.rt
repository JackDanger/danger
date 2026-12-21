// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two threads count, both under a lock and with an atomic. No count is lost, and no thread waits forever.

mod counters;

use std::sync::{Leveled, Mutex};
use std::thread;
use counters::{AtomicCounter, Part, Share, Tally};

fn count<Brand>(
    locked: &Mutex<Tally<Brand>, Leveled>,
    atomic: &AtomicCounter,
    shares: (Part<Brand>, Share),
) -> (Part<Brand>, Share)
    requires { specs.AreUnused atomic.now shares }
    ensures { result ≡ specs.counted 50 shares }
    total_if { specs.MayLock locked.now this-call.lock_limit }
    panics_only_if { ⊥ }
{
    let (mut of_locked, mut of_atomic) = shares;
    let mut done = 0;
    while done < 50 {
        let mut guard = locked.lock();
        of_locked = guard.add_one(of_locked);
        guard.unlock();

        of_atomic = atomic.add_one(of_atomic);
        done += 1;
    }
    (of_locked, of_atomic)
}

fn count_on_two_threads<Brand>(tally: Tally<Brand>, left: Part<Brand>, right: Part<Brand>) -> u32
    requires { specs.AreNewShares (0, 1) left right }
    ensures { result ≡ 200 }
    total_if { 2 < this-call.lock_limit }
    panics_only_if { ⊥ }
{
    let locked = Mutex::with_level(tally);
    let (atomic, atomic_left, atomic_right) = AtomicCounter::new();

    let (first, second) = thread::join(
        ||
            requires { specs.AreUnused atomic.now (left, atomic_left) }
            ensures { result ≡ specs.counted 50 (left, atomic_left) }
            total_if { specs.MayLock locked.now this-call.lock_limit }
        {
            count(&locked, &atomic, (left, atomic_left))
        },
        ||
            requires { specs.AreUnused atomic.now (right, atomic_right) }
            ensures { result ≡ specs.counted 50 (right, atomic_right) }
            total_if { specs.MayLock locked.now this-call.lock_limit }
        {
            count(&locked, &atomic, (right, atomic_right))
        },
    );
    locked.into_inner().total(first.0, second.0) + atomic.total(first.1, second.1)
}

/// Its proof is by hand, since only `spawn`'s rows say that the thread has a level.
fn on_new_thread<T, F>(work: F) -> T
where
    F: FnOnce() -> T + Send + 'static,
    T: Drop + Send + 'static,
    requires { F-FnOnce.pre work tt }
    ensures { F-FnOnce.post work tt result }
    total_if {
        2 < this-call.lock_limit
        × F-FnOnce.call_once-total_if (specs.child_call this-call) work tt
        × ((value : T) → T-Drop.drop-total_if (specs.child_call this-call) value)
    }
    panics_only_if {
        specs.AtSomeLimit this-call λ call.
            F-FnOnce.call_once-allows call work tt panic ⊎ ((value : T) × T-Drop.drop-allows call value panic)
    }
{
    thread::spawn(work).join()
}

#[total]
fn main() -> u8
    ensures { result ≡ 200 }
{
    // This thread starts one of its own, and its box is freed by another.
    let total = on_new_thread(||
        ensures { result ≡ 200 }
        total_if { 2 < this-call.lock_limit }
    {
        Box::new(counters::count_from_zero())
    });
    *total as u8
}
