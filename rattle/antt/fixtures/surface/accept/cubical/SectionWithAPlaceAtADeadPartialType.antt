-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A place an operator section leaves open is not text: nothing is written there but the place of a
-- binder. So where the operator expects a partial type whose cofibration can never hold, nothing
-- of the user's is passed over, and no note is given, in whichever order its places come
-- (docs/kernel/cubical.md "Dead positions", "Surface text"; that there is no note:
-- `text_that_some_visit_elaborates_gets_no_note`, crates/antt-elab/src/tests/elab.rs).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌⟨◌⟩◌
abbrev ◌⟨◌⟩◌ : ℕ → ([ 0 = 0 ] → ℕ) → ([ 0 = 1 ] → [ ]) → ℕ
n ⟨ u ⟩ v = n

infixl 6 ◌⟪◌⟫◌
abbrev ◌⟪◌⟫◌ : ℕ → ([ 0 = 1 ] → [ ]) → ([ 0 = 0 ] → ℕ) → ℕ
n ⟪ u ⟫ v = n

abbrev liveThenDead : ℕ → ℕ → ℕ
liveThenDead = (zero ⟨◌⟩◌)

abbrev deadThenLive : ℕ → ℕ → ℕ
deadThenLive = (zero ⟪◌⟫◌)
