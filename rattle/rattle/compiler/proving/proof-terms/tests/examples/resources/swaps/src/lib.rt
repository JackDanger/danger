// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Specs that change their thread's account. Their callers are in `callers`.

mod callers;
mod closures;

use std::sync::{Leveled, Mutex, MutexGuard};

pub fn unlock(guard: MutexGuard<'_, u8>)
    spec { λ run. releasing (λ _ _. panics_only_if (Lift ⊥)) (λ _ guard. guard.debt) run }
{
    guard.unlock()
}

pub fn set_and_drop(mut guard: MutexGuard<'_, u8>, by_name: bool)
    spec { λ run. releasing (λ _ _ _. panics_only_if (Lift ⊥)) (λ _ guard _. guard.debt) run }
{
    *guard = 1;
    if by_name {
        unlock(guard);
    }
}

/// It pays its caller's debt under a lock of its own.
pub fn pay_under(guard: MutexGuard<'_, u8>, inner: &Mutex<u8, Leveled>) -> u8
    spec {
        λ run. total_triple (λ _ _ _ _. panics_only_if (Lift ⊥))
          (λ account _ _ inner. (inner.now ≡ Some 0) × specs.MayWaitFor 0 account) run
          λ account _ guard _ result after. (result ≡ 7) × (specs.paying guard.debt account ≡ after)
    }
{
    let own = inner.lock();
    guard.unlock();
    own.unlock();
    7
}

/// It may sleep at level 2, which is above the lock that it is given.
pub fn wait<'a>(guard: MutexGuard<'a, u8>, mutex: &'a Mutex<u8, Leveled>) -> MutexGuard<'a, u8>
    spec {
        λ run. total_triple (λ _ _ _ _. panics_only_if (Lift ⊥))
          (λ account _ guard mutex. (mutex.now ≡ Some 1)
            × specs.MayWaitFor 1 (specs.paying guard.debt account)
            × specs.MayWaitFor 2 (specs.paying guard.debt account)) run
          λ account _ guard _ result after. (result.debt.level ≡ 1)
            × specs.Acquires result.debt (specs.paying guard.debt account) after
    }
{
    guard.unlock();
    mutex.lock()
}

pub fn pay_after<F: FnOnce() + Drop>(guard: MutexGuard<'_, u8>, work: F) -> F
    spec {
        λ run. total_triple (λ _ _ _ _. panics_only_if (Lift ⊥))
          (λ account _ guard work. F-FnOnce.pre work tt
            × specs.Owes account guard.debt (specs.paying guard.debt account).owes) run
          λ account _ guard _ _ after. specs.paying guard.debt account ≡ after
    }
{
    guard.unlock();
    work
}

pub fn set_and_pay<T>(guard: MutexGuard<'_, T>, flag: &mut u8)
    spec {
        λ run. total_triple (λ _ _ _ _. panics_only_if (Lift ⊥)) (λ _ _ _ _. ⊤) run
          λ account _ guard flag _ after. (flag.new ≡ 1) × (specs.paying guard.debt account ≡ after)
    }
{
    *flag = 1;
}

pub fn in_turns(mutex: &Mutex<u8, Leveled>, mut left: u8)
    spec {
        λ run. total_triple (λ _ _ _ _. panics_only_if (Lift ⊥))
          (λ account _ mutex _. (mutex.now ≡ Some 1) × specs.MayWaitFor 1 account) run
          λ account _ _ _ _ after. account ≡ after
    }
{
    while left > 0 {
        mutex.lock().unlock();
        left -= 1;
    }
}

#[derive(Drop)]
pub struct Task;

impl Task {
    pub fn finish(pin self, guard: MutexGuard<'_, u8>)
        spec {
            λ run. total_triple (λ _ _ _ _. panics_only_if (Lift ⊥)) (λ _ _ _ _. ⊤) run
              λ account _ _ guard _ after. specs.paying guard.debt account ≡ after
        }
    {
        guard.unlock()
    }
}
