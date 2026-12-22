-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- This is reject/clauses/TheScrutineeInATuplesComponentThatTheHypothesisTakes.antt written as its refusal says: `suc k` for `n`. By hand: with E j = the `elim` at j, E 0 = 0,
-- E 1 = suc (E 0 + f (0 , 1)) = 2, E 2 = suc (E 1 + f (0 , 2)) = 5.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Eq (A : Type 0) (a : A) : A → Type 0 where
  rfl : Eq A a a

infixl 20 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc n + m = suc (n + m)

abbrev f : ℕ × ℕ → ℕ
f (zero , n) = n
f (suc m , n) = elim n [ zero ↦ zero | suc (k → hk) ↦ suc (hk + f (m , suc k)) ]

abbrev t : Eq ℕ (f (suc zero , suc (suc zero))) (suc (suc (suc (suc (suc zero)))))
t = rfl
