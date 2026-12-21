-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A path constructor whose face is one of its own recursive fields (`dp x i` is `x` at `i = 1`), matched at a type whose index is a constructor. The index equations are
-- taken in front of the cube, so the call meets that face by computation (matches §14.2).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data D : Bool → Type 0 where
  dn : D false
  ds : D false → D false
  dp : (x : D false) (i : 𝕀) → D false [ i = 0 ↦ ds x | i = 1 ↦ x ]

abbrev g : D false → ℕ
g dn = zero
g (ds x) = g x
g (dp x i) = g x

on_the_path : (x : D false) (i : 𝕀) → Id ℕ (g (dp x i)) (g x)
on_the_path x i = refl
