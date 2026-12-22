-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- reject/hits/RecursionThroughSiblingBeneathPendingCube by its remedy: `qp`'s, `north`'s and `south`'s clauses match the field and recur on it as the
-- clauses under `merid` do, so each face holds by computation (matches §14.5).
data Bool : Type 0 where
  true false : Bool
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Susp (A : Type 0) : Type 0 where
  north south : Susp A
  merid : (a : A) (i : 𝕀) → Susp A [ i = 0 ↦ north | i = 1 ↦ south ]
data Qn : Type 0 where
  qp : ℕ → Qn
  ln : (a : Susp Bool) (b : ℕ) (i : 𝕀) → Qn [ i = 0 ↦ qp b | i = 1 ↦ qp b ]
abbrev f : Qn → ℕ
f (qp zero) = zero
f (qp (suc n)) = suc (f (qp n))
f (ln north zero i) = zero
f (ln north (suc n) i) = suc (f (ln north n i))
f (ln south zero i) = zero
f (ln south (suc n) i) = suc (f (ln south n i))
f (ln (merid true k) zero i) = zero
f (ln (merid true k) (suc n) i) = suc (f (ln (merid true k) n i))
f (ln (merid false k) zero i) = zero
f (ln (merid false k) (suc n) i) = suc (f (ln (merid false k) n i))

abbrev probe : (k i : 𝕀) → ℕ
probe k i = f (ln (merid true k) (suc (suc zero)) i)
