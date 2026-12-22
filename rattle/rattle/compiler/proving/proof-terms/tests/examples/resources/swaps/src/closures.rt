// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Closures for a bound that is `OnAccount`.

use core::marker::OnAccount;
use std::sync::MutexGuard;

type Guard = MutexGuard<'static, u8>;

fn either<F: FnOnce(u8) + OnAccount>(work: F) -> F {
    work
}

fn with_triple<F: FnOnce(Guard) + OnAccount + 'static>(work: F) -> F
    requires { F-FnOnce-call_once-rule.is_given ≡ true }
{
    work
}

fn passed_on<F: FnOnce(Guard) + OnAccount + 'static>(work: F) -> F
    requires { F-FnOnce-call_once-rule.is_given ≡ true }
{
    with_triple(work)
}

pub fn paying_closure() {
    let _work = passed_on(
        |guard: Guard|
            spec {
                λ run. total_triple (λ _ _ _. panics_only_if ⊥) (λ _ _ _. ⊤) run
                  λ account _ guard _ account_after. specs.paying guard.debt account ≡ account_after
            }
        { guard.unlock() },
    );
}

pub fn plain_closure() {
    either(|_: u8| {})(1)
}

pub fn plain_bound<F: FnOnce(u8)>(work: F) -> F {
    either(work)
}

fn for_one_lifetime<F: FnOnce(&'static u8) + OnAccount>(work: F) -> F {
    work
}

pub fn from_any_lifetime<F: FnOnce(&u8)>(work: F) -> F {
    for_one_lifetime(work)
}
