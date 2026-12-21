-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The hypothesis for `d1`'s field (call it `hn`) in scope while a constructor field matched at
-- ANOTHER argument (`wr`'s `m`) is split beneath a path-constructor pattern (
-- matches §11.5 with matches §14.4's commuted cube). The case tree splits `w`, then `d`, then
-- `s`, then `m`. (a') acts at the split of `d`, ABOVE the higher inductive type: its motive
-- re-binds `wr`'s field, so `hn` is bound GENERAL over it (`ℕ → E s → ℕ`) and no longer covaries
-- with `m` — so the split of `m` beneath `base` re-binds only `e`, and beneath `loop k` (where (a')
-- is off) that split re-binds nothing, and `n`, `hn` reach it as the cube's own re-bound members.
-- Without (a') `hn` covaried with `m` and the call on `m` was refused as quantifying over a hypothesis
-- nothing could supply ("two constructors deep"). The values are what the clauses say:
-- `c12 s (wr m) d0 e = m`, and `c12 s (wr k) (d1ʲ d0) e = 0` for j ≥ 1.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
abbrev E : S¹ → Type 0
E base = Bool
E (loop i) = Bool
data D (s : S¹) : Type 0 where
  d0 : D s
  d1 : D s → D s
data W : Type 0 where
  wr : ℕ → W

abbrev c12 : (s : S¹) → W → D s → E s → ℕ
c12 s (wr m) d0 e = m
c12 base (wr zero) (d1 n) e = c12 base (wr zero) n e
c12 base (wr (suc m)) (d1 n) e = c12 base (wr m) (d1 n) e
c12 (loop k) (wr zero) (d1 n) e = c12 (loop k) (wr zero) n e
c12 (loop k) (wr (suc m)) (d1 n) e = c12 (loop k) (wr m) (d1 n) e

abbrev two : ℕ
two = suc (suc zero)
abbrev probe : (k : 𝕀) → ℕ × ℕ × ℕ
probe k = (c12 base (wr two) (d1 d0) true , c12 (loop k) (wr two) (d1 (d1 d0)) false , c12 base (wr two) d0 true)
