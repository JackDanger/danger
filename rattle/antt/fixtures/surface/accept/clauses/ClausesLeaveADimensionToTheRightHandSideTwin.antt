-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Beside accept/clauses/ClausesLeaveADimensionToTheRightHandSide.antt, both ways round. In `h` the dimension is
-- among the patterns: it is kept outside the motive, and the goal at the split is `ℕ`. In `h'` the result is the
-- extension type with no faces, which is a type, so the motive may end in it.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev h : ℕ → (i : 𝕀) → ℕ
h zero i = zero
h (suc n) i = suc (h n i)

abbrev h' : ℕ → (i : 𝕀) → ℕ [ ]
h' zero = λ i. zero
h' (suc n) = λ i. suc (h' n i)
