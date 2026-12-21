-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Slip.ToEquiv where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv.Base
open import Agda.Builtin.Cubical.Glue using (primGlue)
open import Cubical.Data.Nat.Base
open import Slip.ToEquivDep

-- The equivalence at i = i0 mentions the imported 'b'. The converter reshapes it into antt's
-- form of an equivalence, which binds the point of the codomain, and calls that binder 'b'.
p : ℕ ≡ ℕ
p i = primGlue ℕ
  (λ { (i = i0) → ℕ ; (i = i1) → ℕ })
  (λ { (i = i0) → (idfun ℕ , pf b) ; (i = i1) → idEquiv ℕ })
