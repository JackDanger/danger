// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! This program's verdict says that it never aborts for lack of heap, so it can't meet its `ensures` that way.

fn half(number: u8) -> u8
    ensures { result ≡ number / 2 }
    spec { λ run. limited_to (λ _ _. no_effects) this-clauses run }
{
    number / 2
}

fn main() -> u8
    ensures { result ≡ 42 }
    spec { λ run. limited_to (λ _. all_but runs_out_of_heap) this-clauses run }
{
    half(84)
}
