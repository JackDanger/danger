-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Impostor.Spoof where

open import Cubical.Foundations.Prelude
open import Cubical.Core.Glue
open import Cubical.Data.Nat.Base
import Cubical.Foundations.Equiv.Base as E
import Cubical as C

-- The i = i1 face's equivalence has the library's qualified name as its own, letter for
-- letter, and is another definition: of the file Cubical.agda, not of the library's
-- Cubical/Foundations/Equiv/Base.agda.
spoof : ℕ ≡ ℕ
spoof i = Glue ℕ (λ { (i = i0) → (ℕ , E.idEquiv ℕ) ; (i = i1) → (ℕ , C.Foundations.Equiv.Base.idEquiv ℕ) })
