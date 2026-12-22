-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Slip.OwnPath where

open import Cubical.Foundations.Prelude hiding (Path)
import Cubical.Core.Primitives as P
open import Cubical.Data.Nat.Base

-- This module's own Path, an inductive family, beside the library's, which is reached short
-- of its arguments: the converter writes the support module's 'Path' by name.
data Path {ℓ} (A : Type ℓ) : A → A → Type ℓ where
  nil : (a : A) → Path A a a

pp : (A : Type) → A → A → Type
pp = P.Path

own : Path ℕ zero zero
own = nil zero

-- 'pp' is the cubical path type.
test-pp : pp ℕ zero zero ≡ (zero ≡ zero)
test-pp = refl

loop : pp ℕ zero zero
loop = λ _ → zero
