-- expect: accept
-- nf: d2
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- `elim [cases]` without a scrutinee is the eliminator as a function of the argument it stands for (docs/elaborator/s4 §4.10 rule 1). The recursion
-- goes by the named hypothesis, `suc (n → h) ↦ suc (suc h)`: the remedy of reject/clauses/ElimLambda (matches §12.6).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pred : ℕ → ℕ
pred = elim [ zero ↦ zero | suc n ↦ n ]

abbrev double : ℕ → ℕ
double = elim
  [ zero ↦ zero
  | suc (n → h) ↦ suc (suc h)
  ]

abbrev d2 : ℕ
d2 = double (pred (suc (suc (suc zero))))
