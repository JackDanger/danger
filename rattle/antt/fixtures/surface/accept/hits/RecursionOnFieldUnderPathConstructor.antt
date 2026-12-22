-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Recursion through the field of a path constructor's field: under `merid (suc m) i` the split
-- on merid's field is made at the cube's type (matches §14, cubes open late), so the
-- induction hypothesis for `m` is a LINE over the constructor's dimension — the function's value
-- along `merid m` — and the structural call `halve (merid m i)` is that hypothesis TAKEN AT the
-- dimension, `h @ i` (matches §11.8). Cubical Agda accepts the twin.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Susp (A : Type 0) : Type 0 where
  north : Susp A
  south : Susp A
  merid : (a : A) (i : 𝕀) → Susp A [ i = 0 ↦ north | i = 1 ↦ south ]

abbrev halve : Susp ℕ → ℕ
halve north = zero
halve south = zero
halve (merid zero i) = zero
halve (merid (suc m) i) = halve (merid m i)

abbrev probe : (i : 𝕀) → ℕ
probe i = halve (merid (suc (suc zero)) i)
