-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Copies under a module's own parameters and under binders: the original's parameter is given
-- by terms over what is bound there.
module Under where

open import Base
import Param

module In (X : Set) (f : X → X) where
  open Param (X → X) public

  ys : List
  ys = f ∷ []

  r : Pair
  r = mkPair f f

  firstOf : Pair → X → X
  firstOf q = Pair.fst q

  count : List → ℕ
  count []       = zero
  count (g ∷ gs) = suc (count gs)

  vv : Vec ℕ (suc zero)
  vv = cons f zero nil

-- from outside, at bound variables
k : (Y : Set) (y : Y → Y) → In.List Y y
k Y y = In._∷_ {Y} {y} y (In.[] {Y} {y})

g : (n : ℕ) → let open Param (n ≡ n) in List
g n = let open Param (n ≡ n) in refl ∷ []

h : (B : Set) (b : B) → let open Param B in Pair
h B b = let open Param B in mkPair b b

h-fst : Param.Pair.fst (h Bool true) ≡ true
h-fst = refl
