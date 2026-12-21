-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Sibling uniformity: a leaf speaks for a tuple's COMPONENT beneath its variable (matches §11.5).
-- The position that `base`'s clauses split is a component of the tuple `t` that the
-- `loop k` clause keeps whole: a step longer than `t`'s position and with the same constructors (`bx`), a tuple adding none.
-- Values: 2, 1.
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
data B : Type 0 where
  bx : ℕ × D → B
abbrev EB : S¹ → Type 0
EB base = B
EB (loop i) = B
abbrev f : W → (a : S¹) → EB a → ℕ
f (wr m) base (bx (p , d0)) = m
f (wr m) base (bx (p , d1 n)) = suc m
f (wr m) (loop k) (bx t) = elim t.1 [ d0 ↦ m | d1 (n → h) ↦ suc m ]
abbrev probe : (k : 𝕀) → ℕ × ℕ
probe k = (f (wr (suc zero)) (loop k) (bx (zero , d1 d0)) , f (wr (suc zero)) base (bx (zero , d0)))
