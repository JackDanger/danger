-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
-- A data type's parameter that is not the same wherever the type occurs in its constructors' types is
-- printed as an index, and so are the parameters after it (fixtures/slips, VariedParameter). Levels
-- are another matter: antt writes them in front of the binders, and no level argument is printed
-- inside the declaration. (A level that varies is a hole: fixtures/left-out.)
module Slip.VariedLevel where

open import Cubical.Foundations.Prelude
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

-- a level that is the same throughout, before the parameter that varies, is no bar to the index
data P8 (ℓ : Level) (A : Type ℓ) (n : ℕ) : Type ℓ where
  p80 : A → P8 ℓ A n
  p8  : P8 ℓ A (suc n) → P8 ℓ A n

u8 : P8 ℓ-zero ℕ zero
u8 = p8 (p8 (p80 zero))
