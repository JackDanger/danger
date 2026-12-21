// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Closures that borrow as a scope's threads do, and that any thread may run. With these, a pool's
//! threads can outlive what their work borrows.

use core::marker::Owns;
use crate::alloc::{allocate_one, deallocate_one};
use crate::intrinsics;
use super::{Job, Scope};

/// A closure that is ready to run. Its type names neither the closure nor what it borrows.
///
/// A contract sees whether it may panic.
pub struct Deferred {
    entry: unsafe fn(*mut u8),
    job: *mut u8,
}

unsafe impl Owns for Deferred {
    ghost Value = { Bool };
    ghost decode = { λ _. specs.deferred.may_panic_in };
    ghost definition = { specs.deferred.definition };
}

unsafe impl Send for Deferred {}

impl Deferred {
    #[partial]
    pub fn run(self)
        panics_only_if { self ≡ true }
    {
        drop(self)
    }
}

/// This runs it too, so that its scope can end.
impl Drop for Deferred {
    #[partial]
    fn drop(&mut self)
        panics_only_if { self ≡ true }
    {
        unsafe { (self.entry)(self.job) }
    }
}

#[partial]
pub(super) fn prepare<'env, F>(scope: &Scope<'env>, work: F) -> Deferred
where
    F: FnOnce() + Send + 'env,
    ghost may_panic: { Bool }
    requires is_ready { F-FnOnce.pre work tt }
    requires is_declared { (call : _) → F-FnOnce.call_once-allows call work tt panic → may_panic ≡ true }
    ensures { result ≡ may_panic }
    panics_only_if { ⊥ }
{
    let running = scope.enter();

    let job: *mut Job<F> = unsafe { intrinsics::retype(allocate_one::<Job<F>>()) };
    unsafe { intrinsics::store(job, Job { work, running }) };
    Deferred { entry: run::<F>, job: job as *mut u8 }
}

#[partial]
unsafe fn run<F: FnOnce()>(job: *mut u8)
    spec rows { specs.deferred.runs (types.thread-scoped-Job-name F-name) F-FnOnce-call_once }
{
    let job = job as *mut Job<F>;
    let Job { work, running } = unsafe { intrinsics::load(job) };
    unsafe { deallocate_one::<Job<F>>(intrinsics::retype(job)) };
    work();

    // This subtracts 1. The count may be freed at once, but waking reads no memory.
    if unsafe { intrinsics::fetch_add(running, !0) } == 1 {
        intrinsics::wake_all(running);
    }
}
