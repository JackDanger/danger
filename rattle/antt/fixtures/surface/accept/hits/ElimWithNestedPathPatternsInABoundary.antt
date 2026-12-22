-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An `elim` expression with nested path-constructor patterns, in the boundary of a path constructor that is being declared. It is compiled as any
-- local `elim` is, each path case held to its faces (matches §12.5, §14.5): here every face holds, the values being `zero` and `m` whichever circle's
-- point or loop is met.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data W2 : Type 0 where
  w2 : S¹ → S¹ → ℕ → W2
data DW : Type 0 where
  dpt : ℕ → DW
  dln : (r : DW) (x : W2) (i : 𝕀) → DW [ i = 0 ↦ dpt (elim x [ w2 base base zero ↦ zero | w2 base base (suc m) ↦ m | w2 base (loop j) zero ↦ zero | w2 base (loop j) (suc m) ↦ m | w2 (loop k) base zero ↦ zero | w2 (loop k) base (suc m) ↦ m | w2 (loop k) (loop j) zero ↦ zero | w2 (loop k) (loop j) (suc m) ↦ m ]) | i = 1 ↦ r ]
