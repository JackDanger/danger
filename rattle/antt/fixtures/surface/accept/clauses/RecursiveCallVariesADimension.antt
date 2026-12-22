-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A recursive call varies a dimension that stands before the argument of the recursion, or swaps two (matches §11.5, premise 2).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev f : (i : 𝕀) → ℕ → ℕ
f i zero = zero
f i (suc n) = suc (f 0 n)

abbrev f' : ℕ → (i : 𝕀) → ℕ
f' zero i = zero
f' (suc n) i = suc (f' n 1)

abbrev g : (i j : 𝕀) → ℕ → ℕ
g i j zero = zero
g i j (suc n) = suc (g j i n)

abbrev add : ℕ → ℕ → ℕ
add zero m = m
add (suc n) m = suc (add n m)

abbrev «use» : (i j : 𝕀) → ℕ
«use» i j = add (f i (suc (suc zero))) (add (f' (suc zero) j) (g i j (suc zero)))
