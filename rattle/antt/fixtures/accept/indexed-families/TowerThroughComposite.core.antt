-- expect: accept
-- nf: twiceComposite
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A coercion back and forth at an indexed family whose argument is an fhcom inside the first
-- walk's fcoe: the second walk goes rule 2 → rule 1, so the index tuple rule 2 leaves unread is
-- computed by rule 1 (the carried tuple's late path), and every piece lands where CH Fig. 8 says.

data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil  : Vec A zero
  vcons : (m : ℕ) → A → Vec A m → Vec A (suc m)

one : ℕ
one = suc zero

single : (A : Type 0) → A → Vec A one
single = λ A x. vcons zero x vnil

twiceComposite : (A : 𝕀 → Type 0) (x y : A 0) (p : Path (A 0) x y) (j : 𝕀) → Vec (A 0) one
twiceComposite = λ A x y p (j : 𝕀).
  coe 1 0 (z. Vec (A z) one) (coe 0 1 (z. Vec (A z) one)
    (hcom 0 1 (Vec (A 0) one) [j = 0 ↦ k. single (A 0) (p @ k)] (single (A 0) x)))
