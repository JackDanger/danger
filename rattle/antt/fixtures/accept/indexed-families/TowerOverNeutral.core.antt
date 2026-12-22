-- expect: accept
-- nf: thriceVar
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Three coercions at an indexed family over a variable: each walk goes through the fcoe layers the
-- earlier ones left (rule 2) and is stuck at the bottom, where the stuck tcoe's index tuple is the
-- one read off the innermost fcoe's line.

data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil  : Vec A zero
  vcons : (m : ℕ) → A → Vec A m → Vec A (suc m)

one : ℕ
one = suc zero

thriceVar : (A : 𝕀 → Type 0) (n : ℕ) (v : Vec (A 0) n) → Vec (A 1) n
thriceVar = λ A n v. coe 0 1 (z. Vec (A z) n) (coe 1 0 (z. Vec (A z) n) (coe 0 1 (z. Vec (A z) n) v))
