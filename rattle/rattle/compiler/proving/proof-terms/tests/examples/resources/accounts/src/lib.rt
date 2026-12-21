// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Specs that read their thread's account and leave it alone, and their callers.

#[total]
fn work() {}

fn wait() {
    loop {}
}

pub fn anywhere(n: u8) -> u8
    spec {
        λ run. total_triple (λ _ _ _. panics_only_if (Lift ⊥)) (λ _ _ n. n < 9) run
          λ account _ n result account_after. (result ≡ n) × (account ≡ account_after)
    }
{
    work();
    n
}

/// Only a thread in debt can call it, and that triple has to hold too.
pub fn in_debt() -> u8
    spec {
        λ run. partial_triple (λ _ _. any_effects) (λ account _. account.owes ≢ []) run
          λ account _ result account_after. (result ≡ 3) × (account ≡ account_after)
    }
{
    3
}

pub fn while_free(go: bool)
    spec {
        λ run. partial_triple (λ _ _ _. any_effects) (λ account _ _. account.owes ≡ []) run
          λ account _ _ _ account_after. account ≡ account_after
    }
{
    if go {
        anywhere(1);
    }
    wait();
}

pub fn nested()
    spec {
        λ run. partial_triple (λ _ _. any_effects) (λ account _. account.owes ≡ []) run
          λ account _ _ account_after. account ≡ account_after
    }
{
    while_free(true);
}

pub fn either(n: u8) -> u8
    spec {
        λ run. total_triple (λ _ _ _. panics_only_if (Lift ⊥)) (λ _ _ n. n ≡ 1) run
            (λ account _ _ result account_after. (result ≡ 1) × (account ≡ account_after))
          × partial_triple (λ _ _ _. any_effects) (λ _ _ _. ⊤) run
            (λ account _ _ _ account_after. account ≡ account_after)
    }
{
    n
}

pub fn partial_caller() {
    nested();
}

#[total]
pub fn total_caller() -> u8
    ensures { result ≡ 2 }
{
    anywhere(2)
}

fn small(n: u8)
    total_if { n < 9 }
{
}

/// The loop needn't end, since nothing is owed.
pub fn busy<level l>(go: bool)
    logic l
    spec {
        λ run. partial_triple (λ _ _ _. any_effects)
          (λ account _ _. account.owes ≡ []) run
          λ account _ _ _ account_after. account ≡ account_after
    }
{
    while go {
        small(1);
    }
}
