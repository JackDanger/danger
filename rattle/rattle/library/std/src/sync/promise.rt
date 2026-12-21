// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A promised notification, which gives a `Condvar` a level and makes waiting for it total.
//!
//! Keep the `Flag` in a mutex of a lower level, beside the data that it speaks for. A mutex remembers only its
//! value's type, so a brand `B` says which promise a flag belongs to.

use core::marker::{OnAccount, Owns, PhantomData};
use crate::alloc::allocate_one;
use crate::intrinsics;
use crate::sync::{Condvar, Leveled, Mutex, MutexGuard};
use crate::thread::{Errand, make_room, note_spawn, run_owing};

/// The right to make one promise. A contract sees the level that it will have.
pub struct Brand<B>(PhantomData<*mut B>);

unsafe impl<B> Owns for Brand<B> {
    ghost Value = { specs.notice.Level };
    ghost decode = { λ _. specs.notice.level_in };
    ghost definition = { specs.notice.brand_definition B-name };
}

impl<B> Brand<B> {
    pub fn with_level(self) -> Brand<B>
        ghost level: { specs.notice.Level }
        ensures { result ≡ level }
        panics_only_if { ⊥ }
    {
        self
    }
}

/// Work that can use any brand.
pub trait Branded<R> {
    /// A generic method can't have a `total_if`, so one that takes locks asks for its lock limit here.
    ghost min_lock_limit: { ℕ } = { 0 };
    ghost gives: { Self → R → Type 0 } = { λ _ _. ⊤ };

    fn run<B: 'static>(self, brand: Brand<B>) -> R
        requires { min_lock_limit ≤ this-call.lock_limit }
        ensures { gives self result };
}

/// Runs `work` with a new brand.
pub fn with_brand<R, W: Branded<R>>(work: W) -> R
    requires { W-Branded.min_lock_limit ≤ this-call.lock_limit }
    ensures { W-Branded.gives work result }
{
    run_as::<(), R, W>(work, Brand(PhantomData))
}

fn run_as<B: 'static, R, W: Branded<R>>(work: W, brand: Brand<B>) -> R
    requires { W-Branded.min_lock_limit ≤ this-call.lock_limit }
    ensures { W-Branded.gives work result }
{
    work.run(brand)
}

impl Condvar {
    /// The thread has a debt at the brand's level until it notifies.
    #[partial]
    pub fn promise<'a, B>(&'a mut self, brand: Brand<B>) -> (Promise<'a, B>, Waiter<'a, B>, Flag<B>)
        spec {
            λ run. acquiring (λ _ _ _. panics_only_if (Lift ⊥)) (λ made. made.0.debt)
                (λ call self brand. specs.notice.MayTake brand call.lock_limit) run
                λ _ self brand result. specs.notice.IsNew brand result.0 result.1 result.2
        }
    {
        intrinsics::forget(brand);
        let word = &raw mut *self.word();
        unsafe { intrinsics::store(word, 0) };
        (
            Promise {
                word,
                brand: PhantomData,
            },
            Waiter {
                word,
                brand: PhantomData,
            },
            Flag {
                is_set: false,
                brand: PhantomData,
            },
        )
    }
}

/// It has to be kept, so it can't be dropped.
pub struct Promise<'a, B> {
    word: *mut u32,
    brand: PhantomData<*mut (&'a u32, B)>,
}

unsafe impl<'a, B> Owns for Promise<'a, B> {
    ghost Value = { specs.notice.Promise };
    ghost decode = { λ _. specs.notice.promise_in };
    ghost definition = { specs.notice.promise_definition Self-mir B-name lifetime-a };
}

unsafe impl<B> Send for Promise<'_, B> {}

impl<B> Promise<'_, B> {
    /// Sets the flag, wakes every waiter and pays the debt.
    #[partial]
    pub fn notify_all(self, flag: &mut Flag<B>)
        spec { λ run. releasing (λ _ _ _. panics_only_if (Lift ⊥)) (λ _ self _. self.debt) run }
    {
        let word = self.word;
        intrinsics::forget(self);
        flag.is_set = true;
        unsafe { intrinsics::atomic_store(word, 1) };
        intrinsics::wake_all(word);
    }
}

impl<B: 'static> Promise<'static, B> {
    /// Hands the debt to a new thread, which nobody joins. `work` gets the promise and has to keep it.
    ///
    /// Its spec is a `total_triple`, so it ends, and it may take only locks below the promise's level.
    /// A debt changes hands only once.
    #[partial]
    pub fn spawn<level l, F>(self, work: F)
    where
        Self: Send,
        F: FnOnce(Self) + OnAccount + Send + 'static,
        logic l
        spec {
            λ run. total_triple
                (λ _ _ self work. panics_only_if (specs.handing.MayPanic {l} F-FnOnce-call_once-rule work self))
                (λ account _ self work.
                    specs.handing.MayHandOver self account
                    × specs.handing.WillKeep {l} F-FnOnce-call_once-rule work self) run
                λ account _ self work _ account_after. specs.notice.paying self.debt account ≡ account_after
        }
    {
        note_spawn();
        let job: *mut Errand<Self, F> = unsafe {
            intrinsics::retype(allocate_one::<Errand<Self, F>>())
        };
        unsafe {
            intrinsics::store(
                job,
                Errand {
                    work,
                    argument: self,
                },
            )
        };
        if unsafe { intrinsics::spawn(run_owing::<Self, F>, job, 0) } {
            return;
        }
        make_room();
        if !unsafe { intrinsics::spawn(run_owing::<Self, F>, job, 0) } {
            intrinsics::heap_overflow();
        }
    }
}

/// Whether the promise has been kept.
pub struct Flag<B> {
    is_set: bool,
    brand: PhantomData<*mut B>,
}

unsafe impl<B> Owns for Flag<B> {
    ghost Value = { Bool };
    ghost decode = { λ _. specs.notice.is_on };
    ghost definition = { specs.notice.flag_definition Self-mir B-name };
}

unsafe impl<B> Send for Flag<B> {}

impl<B> Drop for Flag<B> {
    fn drop(&mut self);
}

pub struct Waiter<'a, B> {
    word: *mut u32,
    brand: PhantomData<*mut (&'a u32, B)>,
}

unsafe impl<'a, B> Owns for Waiter<'a, B> {
    ghost Value = { specs.notice.Waiter };
    ghost decode = { λ _. specs.notice.waiter_in };
    ghost definition = { specs.notice.waiter_definition Self-mir B-name lifetime-a };
}

unsafe impl<B> Send for Waiter<'_, B> {}

impl<B> Drop for Waiter<'_, B> {
    fn drop(&mut self);
}

impl<B> Waiter<'_, B> {
    /// Makes two of it, for two threads.
    pub fn split(self) -> (Self, Self)
        ensures { result ≡ (self, self) }
        panics_only_if { ⊥ }
    {
        let word = self.word;
        (
            self,
            Waiter {
                word,
                brand: PhantomData,
            },
        )
    }

    pub fn finds_set(&mut self, flag: &mut Flag<B>) -> bool
        ensures reads { result ≡ flag.old }
        ensures after_waiting { self.old.has_waited ≡ true → flag.old ≡ true }
        ensures same { (self.new ≡ self.old) × (flag.new ≡ flag.old) }
        panics_only_if { ⊥ }
    {
        flag.is_set
    }

    /// Sleeps until the promise is kept.
    pub fn sleep(&mut self)
        ensures { self.new ≡ record self.old { has_waited = true } }
        total_if { specs.notice.MayTake self.old.level this-call.lock_limit }
        panics_only_if { ⊥ }
    {
        self.sleep_in_debt()
    }

    /// Unlocks the guard, sleeps until the promise is kept, and locks the mutex.
    #[partial]
    pub fn wait<'m, T>(
        &mut self,
        mutex: &'m Mutex<T, Leveled>,
        guard: MutexGuard<'m, T>,
    ) -> MutexGuard<'m, T>
        spec {
            λ run. total_triple (λ _ _ _ _ _. panics_only_if (Lift ⊥))
                (λ account _ self mutex guard.
                    specs.notice.MayWait self.old mutex.now (specs.notice.paying guard.debt account)) run
                λ account _ self mutex guard result account_after. record {
                    has_waited : self.new ≡ record self.old { has_waited = true };
                    is_owed : result.debt.is_owed ≡ true;
                    level : result.debt.level ≡ specs.mutex.level_or_zero mutex.now;
                    acquires : specs.notice.Acquires result.debt (specs.notice.paying guard.debt account) account_after;
                }
        }
    {
        guard.unlock();
        self.sleep_in_debt();
        mutex.lock()
    }

    /// A call's lock limit doesn't rise when it unlocks a guard, so this asks only about the account.
    #[partial]
    fn sleep_in_debt(&mut self)
        spec {
            λ run. total_triple (λ _ _ _. panics_only_if (Lift ⊥))
                (λ account _ self. specs.notice.MayWaitFor self.old.level account) run
                λ account _ self _ account_after.
                    (self.new ≡ record self.old { has_waited = true }) × (account ≡ account_after)
        }
    {
        let word = self.word;
        while unsafe { intrinsics::atomic_load(word) } == 0 {
            unsafe { intrinsics::wait(word, 0) };
        }
    }
}
