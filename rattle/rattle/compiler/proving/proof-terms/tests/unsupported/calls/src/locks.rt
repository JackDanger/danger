// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Locks.

// Limit: In a total function, calling `unlock()` on a parameter's guard that has a level.
// Error: unlock-owes_nothing
pub mod given_guard {
    #[total]
    pub fn case(guard: std::sync::MutexGuard<'_, u8>) {
        guard.unlock()
    }
}

// Limit: Taking locks in order of rising level, even if every thread does.
// Error: needs a known level, below that of any lock that is still held: `lock-first`
pub mod rising_levels {
    use std::sync::{Leveled, Mutex};

    pub fn case(low: &Mutex<u8, Leveled>, high: &Mutex<u8, Leveled>)
        requires { (low.now ≡ Some 0) × (high.now ≡ Some 1) }
    {
        let first = low.lock();
        high.lock().unlock();
        first.unlock()
    }
}

// Limit: Inferring a closure's `total_if`.
// Error: write the callee's `total_if` on the closure
pub mod inferred_limit {
    fn limited()
        total_if { 2 < this-call.lock_limit }
    {}

    pub fn case()
        total_if { 2 < this-call.lock_limit }
    {
        let call = || limited();
        call()
    }
}

// Limit: Sharing a future that holds a type which is `Sync` and isn't `Send`.
// Error: hold a type that proofs can't send
pub mod shared_future {
    async fn keep(_guard: std::sync::MutexGuard<'_, u8>) {}

    fn share<T: Sync>(_it: &T) {}

    pub fn case(guard: std::sync::MutexGuard<'_, u8>) {
        share(&keep(guard))
    }
}

// Limit: Holding a lock with a level across an `await`.
// Error: has goals that its tactic doesn't prove
pub mod across_await {
    use std::sync::{Leveled, Mutex};

    async fn pause() {}

    pub async fn case(mutex: &Mutex<u8, Leveled>) {
        let guard = mutex.lock();
        pause().await;
        guard.unlock()
    }
}

// Limit: Calling `unlock()` in a total `async fn`, or in a function with clauses about IO.
// Error: a call like `unlock()` in a total async function, or in one with clauses about IO
pub mod in_future {
    use std::sync::{Leveled, Mutex};

    #[total]
    pub async fn case(mutex: &Mutex<u8, Leveled>) {
        mutex.lock().unlock()
    }
}

// Limit: Calling `unlock()` in a total `async fn`, or in a function with clauses about IO.
// Error: a call like `unlock()` in a total async function, or in one with clauses about IO
pub mod with_io {
    use std::sync::{Leveled, Mutex};

    pub fn case(mutex: &Mutex<u8, Leveled>)
        ensures io { io.new ≡ io.old }
    {
        mutex.lock().unlock()
    }
}

// Limit: Calling `unlock()` in a function with starred clauses or a statement by hand.
// Error: in a function that releases a lock
pub mod starred {
    use std::sync::{Leveled, Mutex};

    pub fn case(mutex: &Mutex<u8, Leveled>)
        requires* { specs.ftrue }
    {
        mutex.lock().unlock()
    }
}

// Limit: Calling `unlock()` in a function with starred clauses or a statement by hand.
// Error: in a function that releases a lock
pub mod beside_block {
    use std::sync::{Leveled, Mutex};

    pub fn case(mutex: &Mutex<u8, Leveled>, mut byte: u8) {
        'block: {
            byte = 1;
        }
        mutex.lock().unlock()
    }
}

// Limit: Branches that assign two guards with levels in opposite orders.
// Error: no common order for this guard and another
pub mod opposite_orders {
    use std::sync::{Leveled, Mutex};

    pub fn case(left: &Mutex<u8, Leveled>, right: &Mutex<u8, Leveled>, is_left_first: bool) {
        let _of_left;
        let _of_right;
        if is_left_first {
            _of_left = left.lock();
            _of_right = right.lock();
        } else {
            _of_right = right.lock();
            _of_left = left.lock();
        }
    }
}

// Limit: The body of a function whose spec is `acquiring`.
// Error: a function with no plain contract
pub mod acquires {
    use std::sync::{Leveled, Mutex, MutexGuard};

    pub fn case(mutex: &Mutex<u8, Leveled>) -> MutexGuard<'_, u8>
        spec { λ run. acquiring (λ _ _. any_effects) (λ guard. guard.debt) (λ _ _. ⊥) run λ _ _ _. ⊤ }
    {
        mutex.lock()
    }
}

// Limit: Under a plain contract, a call by a triple that takes on a debt and is given no guard, or that pays two.
// Error: has goals that its tactic doesn't prove
pub mod new_debt {
    use std::sync::{Leveled, Mutex, MutexGuard};

    fn take(mutex: &Mutex<u8, Leveled>) -> MutexGuard<'_, u8>
        spec {
            λ run. partial_triple (λ _ _ _. any_effects) (λ account _ _. account.owes ≡ []) run
              λ account _ _ result after. specs.Acquires result.debt account after
        }
    {
        mutex.lock()
    }

    pub fn case(mutex: &Mutex<u8, Leveled>) {
        take(mutex).unlock()
    }
}

// Limit: Under a plain contract, a call by a triple that takes on a debt and is given no guard, or that pays two.
// Error: has goals that its tactic doesn't prove
pub mod two_debts {
    use std::sync::{Leveled, Mutex, MutexGuard};

    fn pay(first: MutexGuard<'_, u8>, second: MutexGuard<'_, u8>)
        spec {
            λ run. total_triple (λ _ _ _ _. panics_only_if (Lift ⊥)) (λ _ _ _ _. ⊤) run
              λ account _ first second _ after.
                specs.paying second.debt (specs.paying first.debt account) ≡ after
        }
    {
        first.unlock();
        second.unlock()
    }

    pub fn case(outer: &Mutex<u8, Leveled>, inner: &Mutex<u8, Leveled>)
        requires { (outer.now ≡ Some 1) × (inner.now ≡ Some 0) }
    {
        pay(outer.lock(), inner.lock())
    }
}

// Limit: Total recursion through a function whose spec binds the thread's account.
// Error: a cycle of calls through a function whose spec binds the thread's account
pub mod recursive {
    pub fn case(left: u8)
        spec { λ run. total_triple (λ _ _ _. any_effects) (λ _ _ _. ⊤) run λ old _ _ _ new. old ≡ new }
    {
        if left > 0 {
            case(left - 1)
        }
    }
}
