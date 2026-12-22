// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A spec is any predicate on a function's run. `requires` and `ensures` are sugar for one triple.

use core::process;

/// The first triple says that it ends with the quotient, unless the divisor is 0. The second lets it
/// panic, but holds of any arguments.
fn divide(x: u8, y: u8) -> u8
    spec {
        λ run. total (λ _ _ _. panics_only_if (Lift ⊥)) (λ _ _ y. 0 < y) run (λ _ x y result. result ≡ x / y)
            × partial (λ _ _ _. panics_only_if Unit) (λ _ _ _. ⊤) run (λ _ _ y _. 0 < y)
    }
{
    if y == 0 {
        process::abort();
    }
    x / y
}

/// This calls `divide` by its second triple.
fn positive(y: u8) -> u8
    ensures { 0 < result }
{
    divide(1, y);
    y
}

/// This calls it by its first.
#[total]
fn main() -> u8
    ensures { result ≡ 7 }
{
    divide(42, 6)
}
