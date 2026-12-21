// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A total wait for a value that another thread has promised.

use std::sync::promise::{Brand, Branded, Flag, Promise, Waiter, with_brand};
use std::sync::{Condvar, Leveled, Mutex};

struct Slot<B> {
    flag: Flag<B>,
    value: u8,
    ghost is_ready: { flag ≡ true → value ≡ 7 },
}

impl<B> Drop for Slot<B> {
    #[total]
    fn drop(&mut self);
}

fn receive<B>(slot: &Mutex<Slot<B>, Leveled>, mut waiter: Waiter<'_, B>) -> u8
    ensures { result ≡ 7 }
    total_if {
        specs.MayLock slot.now this-call.lock_limit × specs.MayTake waiter.level this-call.lock_limit
    }
    panics_only_if { ⊥ }
{
    loop {
        let mut guard = slot.lock();
        let inside = &mut *guard;
        let (is_set, value) = (waiter.finds_set(&mut inside.flag), inside.value);
        guard.unlock();

        if is_set {
            return value;
        }
        waiter.sleep();
    }
}

fn receive_locked<B>(slot: &Mutex<Slot<B>, Leveled>, mut waiter: Waiter<'_, B>) -> u8
    requires { (slot.now ≡ Some 0) × (waiter.level ≡ 1) }
    ensures { result ≡ 7 }
    total_if { 2 < this-call.lock_limit }
    panics_only_if { ⊥ }
{
    let mut guard = slot.lock();
    loop {
        let inside = &mut *guard;
        if waiter.finds_set(&mut inside.flag) {
            return inside.value;
        }
        guard = waiter.wait(slot, guard);
    }
}

fn exchange<B: 'static>(brand: Brand<B>) -> u8
    ensures { result ≡ 7 }
    total_if { 2 < this-call.lock_limit }
    panics_only_if { ⊥ }
{
    let changed = Box::leak(Box::new(Condvar::new()));
    let brand = brand.with_level();
    let (promise, waiter, flag) = changed.promise(brand);
    let slot = Mutex::with_level(Slot { flag, value: 0 });
    let slot: &'static Mutex<Slot<B>, Leveled> = Box::leak(Box::new(slot));

    promise.spawn(move |promise: Promise<'static, B>| spec {
        λ run. total_triple (λ _ _ _. panics_only_if ⊥)
            (λ account _ _. (slot.now ≡ Some 0) × specs.MayWaitFor 0 account) run
            λ account _ promise _ account_after. specs.paying promise.debt account ≡ account_after
    } {
        let mut guard = slot.lock();
        let inside = &mut *guard;
        inside.value = 7;
        promise.notify_all(&mut inside.flag);
        guard.unlock();
    });

    let (first, second) = waiter.split();
    receive(slot, first);
    receive_locked(slot, second)
}

struct Exchange;

impl Branded<u8> for Exchange {
    ghost min_lock_limit = { 3 };
    ghost gives = { λ _ value. value ≡ 7 };

    #[total]
    fn run<B: 'static>(self, brand: Brand<B>) -> u8 {
        let Exchange = self;
        exchange(brand)
    }
}

#[total]
fn main() -> u8
    ensures { result ≡ 7 }
{
    with_brand(Exchange)
}
