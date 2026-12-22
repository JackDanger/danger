// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `2` right under `f` is the next statement, and one further in is `f`'s argument. The test indents
//! this whole file by several amounts, and `../meaning` says what each clause has to be.

pub fn applied() -> u8 ensures {
let ◌>>◌ : (ℕ → ℕ) → ℕ → ℕ = λ _ b. b in let f : ℕ → ℕ = λ _. 3 in
result ≡ do f
              2
} { 3 }

pub fn sequenced() -> u8 ensures {
let ◌>>◌ : (ℕ → ℕ) → ℕ → ℕ = λ _ b. b in let f : ℕ → ℕ = λ _. 3 in
result ≡ do f
            2
} { 2 }

/// The first triple starts in the middle of a line, and the second's `×` isn't indented.
pub fn by_spec() -> u8 spec {
λ run. partial (λ _. any_effects) (λ _. ⊤) run (λ _ result. let ◌>>◌ : (ℕ → ℕ) → ℕ → ℕ = λ _ b. b in let f : ℕ → ℕ = λ _. 3 in result ≡ do f
                                                                                                                                           2)
× total (λ _. panics_only_if (Lift ⊥)) (λ _. ⊤) run (λ _ _. ⊤)
} { 2 }
