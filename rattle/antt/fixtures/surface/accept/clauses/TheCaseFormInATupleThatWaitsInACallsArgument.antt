-- expect: accept
-- nf: v
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- reject/clauses/TheScrutineeInATupleThatWaitsInACallsArgument.antt with the case's form `suc k` for `n`. The tuple's check waits for `pick`'s second
-- argument, inside the recursive call's argument (docs/elaborator/s4 §4.5 "A check waits for its type"). The value is that of the text
-- with `pick {A = ℕ × ℕ}` written, and of accept/clauses/TheCaseFormInATuplesComponentThatTheHypothesisTakes.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 20 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc n + m = suc (n + m)

abbrev pick : {A : Type 0} → A → (A → ℕ) → ℕ
pick a g = g a

abbrev f : ℕ × ℕ → ℕ
f (zero , n) = n
f (suc m , n) = elim n [ zero ↦ zero | suc (k → hk) ↦ suc (hk + f (m , pick (suc k , suc k) (λ (q : ℕ × ℕ). q.1))) ]

abbrev v : ℕ
v = f (suc zero , suc (suc zero))
