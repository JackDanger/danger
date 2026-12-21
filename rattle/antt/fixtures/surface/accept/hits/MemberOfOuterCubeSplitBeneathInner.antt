-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Two higher-inductive arguments matched outer-then-inner, with a later member whose type
-- mentions the OUTER matched argument only, split beneath both path constructors
-- (matches §6.5, the sentence on `Frame::hit_dependents`:
-- such a member counts as dependent for every cube pending beneath that split, in every one of
-- its cases). In `x`'s point cases the inner cube would find `e : E base` free
-- and re-bind it before its dimension; in `x`'s path case `e : E (loop i)` is owed by the
-- outer cube and its split stands inside both cubes: without the rule the outer cube's faces
-- compared the two shapes and the program was refused.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data Susp (A : Type 0) : Type 0 where
  north south : Susp A
  merid : (a : A) (i : 𝕀) → Susp A [ i = 0 ↦ north | i = 1 ↦ south ]
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]

abbrev E : S¹ → Type 0
E base = Bool
E (loop i) = Bool
abbrev ES : Susp Bool → Type 0
ES north = Bool
ES south = Bool
ES (merid a i) = Bool

abbrev t1 : (x : S¹) → (y : S¹) → E x → ℕ
t1 base base true = zero
t1 base base false = suc zero
t1 base (loop j) true = zero
t1 base (loop j) false = suc zero
t1 (loop i) base true = zero
t1 (loop i) base false = suc zero
t1 (loop i) (loop j) true = zero
t1 (loop i) (loop j) false = suc zero

-- with a later free argument as well
abbrev t2 : (x : S¹) → (y : S¹) → (m : ℕ) → E x → ℕ
t2 base base m true = m
t2 base base m false = suc m
t2 base (loop j) m true = m
t2 base (loop j) m false = suc m
t2 (loop i) base m true = m
t2 (loop i) base m false = suc m
t2 (loop i) (loop j) m true = m
t2 (loop i) (loop j) m false = suc m

-- the outer sort with a field
abbrev t3 : (s : Susp Bool) → (y : S¹) → ES s → ℕ
t3 north base true = zero
t3 north base false = suc zero
t3 north (loop j) true = zero
t3 north (loop j) false = suc zero
t3 south base true = zero
t3 south base false = suc zero
t3 south (loop j) true = zero
t3 south (loop j) false = suc zero
t3 (merid a i) base true = zero
t3 (merid a i) base false = suc zero
t3 (merid a i) (loop j) true = zero
t3 (merid a i) (loop j) false = suc zero

abbrev probe : (i j : 𝕀) → ℕ
probe i j = t2 (loop i) (loop j) (t3 (merid true i) (loop j) true) false
