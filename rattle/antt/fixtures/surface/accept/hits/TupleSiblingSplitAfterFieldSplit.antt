-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A tuple argument whose first component's path-constructor field is split (`sqc (suc m) k l`)
-- and whose second component is then split (`base`/`loop j`) — no recursion. The hypothesis
-- for `m` is a function of everything its node generalized AND of what the pending cube
-- re-binds beneath its line (here the second component), so the later split on that component
-- does not drag the hypothesis along by value; its eliminator is then the same term in every
-- branch at the cube's faces (matches §14).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data Sq (A : Type 0) : Type 0 where
  p0 : A → Sq A
  sqc : (a : A) (i j : 𝕀) → Sq A [ i = 0 ↦ p0 a | i = 1 ↦ p0 a | j = 0 ↦ p0 a | j = 1 ↦ p0 a ]
data T2 : Type 0 where
  pt : T2
  lp : (i : 𝕀) → T2 [ i = 0 ↦ pt | i = 1 ↦ pt ]

abbrev f : ((Sq ℕ) × S¹) → T2
f (p0 x0 , base) = pt
f (p0 x0 , loop j) = lp j
f (sqc zero k l , base) = pt
f (sqc zero k l , loop j) = lp j
f (sqc (suc m) k l , base) = pt
f (sqc (suc m) k l , loop j) = lp j

abbrev probe : (k l j : 𝕀) → T2
probe k l j = f (sqc (suc zero) k l , loop j)
