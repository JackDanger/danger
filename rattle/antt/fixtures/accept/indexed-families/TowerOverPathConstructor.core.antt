-- expect: accept
-- nf: twiceLp
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A coercion back and forth at an indexed higher inductive family over a path constructor away
-- from its faces: the second walk goes rule 2 → rule 4, whose line L is built one binder below
-- the walk and whose tubes start walks of their own under their faces.

data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Z (A : Type 0) : ℕ → Type 0 where
  pt : (n : ℕ) → A → Z A n
  lp : (n : ℕ) (x : A) (i : 𝕀) → Z A n [i = 0 ↦ pt n x | i = 1 ↦ pt n x]

twiceLp : (B : 𝕀 → Type 0) (k : ℕ) (x : B 0) (j : 𝕀) → Z (B 0) k
twiceLp = λ B k x (j : 𝕀). coe 1 0 (z. Z (B z) k) (coe 0 1 (z. Z (B z) k) (lp (B 0) k x j))
