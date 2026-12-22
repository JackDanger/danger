-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Under j = 0 the composition is its tube at 1, which is m.

data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

ok : (n m : ℕ) (p : Path ℕ n m) (j : 𝕀) → Sub ℕ [j = 0 ↦ elim ℕ {0} (λ u. ℕ) zero (λ k ih. k) m]
ok = λ n m p (j : 𝕀). let v : ℕ = elim ℕ {0} (λ u. ℕ) zero (λ k ih. k) (hcom 0 1 ℕ [j = 0 ↦ k. p @ k] n) in in_s v
