-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The ordinary dependent-elimination shape over a higher inductive type in clause form: `p1 : (s
-- : Susp ℕ) → codeN s → ℕ` by clauses on `s`, recursing through merid's field. The later argument
-- `e : codeN s` is owed by merid's pending cube (re-bound inside it at `codeN (merid m k)`) and
-- is left to it — NOT also generalized by the field's split at its stale type `codeN s`, whether
-- it enters Ω by position or through its type's mention of `s` (matches §6.5).
data ⊥ : Type 0 where
data Bool : Type 0 where
  true false : Bool
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Susp (A : Type 0) : Type 0 where
  north south : Susp A
  merid : (a : A) (i : 𝕀) → Susp A [ i = 0 ↦ north | i = 1 ↦ south ]
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data J : Type 0 where
  ja jb : J
  jp : (i : 𝕀) → J [ i = 0 ↦ ja | i = 1 ↦ jb ]
data Qx (A : Type 0) : Type 0 where
  qp : A → Qx A
  ln : (a b : A) (i : 𝕀) → Qx A [ i = 0 ↦ qp a | i = 1 ↦ qp b ]
abbrev codeN : Susp ℕ → Type 0
codeN north = Bool
codeN south = Bool
codeN (merid y k) = Bool
abbrev p1 : (s : Susp ℕ) → codeN s → ℕ
p1 north e = zero
p1 south e = zero
p1 (merid zero k) e = zero
p1 (merid (suc m) k) e = p1 (merid m k) e
abbrev probe : (k : 𝕀) → ℕ
probe k = p1 (merid (suc (suc zero)) k) true
