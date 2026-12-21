-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Sibling uniformity, nested matches: a leaf counts for EVERY enclosing match, the outer one too (matches §11.5).
-- `d : D` is owed by neither cube, so every pattern split of it is commuted and meets nothing by congruence. Under `a = loop k`,
-- `b = base` the clause handles `d` with an `elim` expression: for the inner match that leaf stands in a point case and disputes
-- nothing; for the outer one it stands in `loop k`'s case and meets `a = base`'s split of `d` at the face, so no case may take
-- `wr`'s field there. Values: 1, 1.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data W : Type 0 where
  wr : ℕ → W
data D : Type 0 where
  d0 : D
  d1 : D → D
abbrev v : W → S¹ → S¹ → D → ℕ
v (wr m) base base d0 = m
v (wr m) base base (d1 n) = m
v (wr m) base (loop j) d0 = m
v (wr m) base (loop j) (d1 n) = m
v (wr m) (loop k) base d = elim d [ d0 ↦ m | d1 (n → h) ↦ m ]
v (wr m) (loop k) (loop j) d0 = m
v (wr m) (loop k) (loop j) (d1 n) = m
abbrev probe : (k j : 𝕀) → ℕ × ℕ
probe k j = (v (wr (suc zero)) (loop k) (loop j) (d1 (d1 d0)) , v (wr (suc zero)) (loop k) base (d1 d0))
