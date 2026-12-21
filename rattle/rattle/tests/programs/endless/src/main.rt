// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A total function starts a thread that never ends.

use std::thread;

fn serve()
    panics_only_if { ⊥ }
{
    loop {}
}

fn start_worker() -> u8
    spec {
        λ run. total_triple (λ _ _. panics_only_if (Lift ⊥)) (λ account _. specs.MayDetach account) run
            λ account _ result account_after. (result ≡ 7) × (account ≡ account_after)
    }
{
    thread::spawn_endless(||
        total_if { ⊥ }
    {
        serve()
    });
    7
}

fn main() -> u8
    ensures { result ≡ 7 }
{
    start_worker()
}
