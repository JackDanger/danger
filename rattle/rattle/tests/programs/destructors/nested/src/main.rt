// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A destructor holds a `Mutex` at level 1 while it takes one at level 0. `thread_local!` can't write the
//! clause that asks for level 1, so this has the macro's accessor written out.

#![total]

use std::mem::forget;
use std::sync::{Leveled, Mutex};
use std::thread;

#[derive(Clone)]
struct Accounts {
    from: &'static Mutex<u8, Leveled>,
    to: &'static Mutex<u8, Leveled>,
    ghost outer: { from.now ≡ specs.at_level 1 },
    ghost inner: { to.now ≡ specs.at_level 0 },
}

impl Copy for Accounts {}

struct Transfer(Accounts);

impl Drop for Transfer {
    fn drop(&mut self)
        total_if { 2 < this-call.lock_limit }
    {
        let accounts = self.0;
        let from = accounts.from.lock();
        let mut to = accounts.to.lock();
        *to = *from;
        to.unlock();
        from.unlock();
    }
}

struct LocalKey;

#[thread_local]
static PENDING: access::ThreadLocal<Transfer>;

impl LocalKey {
    fn access(value: Option<Transfer>) -> Option<Transfer>
        total_if { MayLockAtExit specs.PENDING-exit_level this-call }
    {
        unsafe {
            access::replace(
                &raw const PENDING,
                value,
                access::destroy::<Transfer>,
                access::stage(&raw const PENDING),
            )
        }
    }
}

fn schedule(accounts: Accounts)
    total_if { MayLockAtExit 1 this-call }
{
    forget(LocalKey::access(Some(Transfer(accounts))));
}

fn on_a_thread(accounts: Accounts)
    total_if { 3 < this-call.lock_limit }
{
    thread::join(move || total_if { MayLockAtExit 1 this-call } { schedule(accounts) }, || {});
}

fn main() -> u8 {
    let from = Box::leak(Box::new(Mutex::with_level(42)));
    let to = Box::leak(Box::new(Mutex::with_level(0)));
    let accounts = Accounts { from, to };
    on_a_thread(accounts);

    // The destructor runs only when a thread ends, so `PENDING` can be set under a lock that it takes.
    let guard = accounts.to.lock();
    schedule(accounts);
    let moved = *guard;
    guard.unlock();
    moved
}
