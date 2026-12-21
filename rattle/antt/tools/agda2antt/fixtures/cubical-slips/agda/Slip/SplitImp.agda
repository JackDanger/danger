-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Slip.SplitImp where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base
open import Slip.SplitDep

-- The converter splits a function over a pair into a private definition over the pair's two
-- components, for which 'g-split' is the first name it would take; the imported 'g.split' is
-- spelled so.
g : (x : Σ ℕ (λ _ → ℕ)) → ℕ
g (zero , b) = zero
g (suc n , b) = g.split n b

test-g : g (suc zero , zero) ≡ suc (suc (suc (suc (suc zero))))
test-g = refl
