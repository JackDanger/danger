-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Slip.RevOwn where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Base
open import Agda.Builtin.Cubical.Glue using (primGlue)
open import Cubical.Data.Nat.Base

-- This module's own definition, spelled like the filler that the converter writes when it
-- reshapes an equivalence and when it reverses a path.
rev : ℕ → ℕ
rev n = n

p : ℕ ≡ ℕ
p i = primGlue ℕ
  (λ { (i = i0) → ℕ ; (i = i1) → ℕ })
  (λ { (i = i0) → idEquiv ℕ ; (i = i1) → idEquiv ℕ })

q : ℕ ≡ ℕ
q i = p (~ i)
