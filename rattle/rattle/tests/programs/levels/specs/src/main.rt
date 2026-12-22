// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A spec on `main` and one on a closure, each with a promise in `Type 1`.

fn main<level l>() -> u8
where
    l >= 1,
    logic l
    spec { λ run. total (λ _. panics_only_if ⊥) (λ _. ⊤) run (λ _ result. (P : ℕ → Type 0) → P 7 → P result) }
{
    let same = |x: u8| -> u8
        spec { λ run. total (λ _ _. panics_only_if ⊥) (λ _ _. ⊤) run (λ _ x result. (P : ℕ → Type 0) → P x → P result) }
    {
        x
    };
    same(7)
}
