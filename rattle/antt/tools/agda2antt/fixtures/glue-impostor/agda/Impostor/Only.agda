-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Impostor.Only where

open import Cubical.Foundations.Prelude
open import Cubical.Core.Glue
open import Cubical.Data.Nat.Base
open import Impostor.Dep

-- This module imports the other module's idEquiv alone, so it is printed bare, 'idEquiv',
-- exactly as the library's would be.
alone : ℕ ≡ ℕ
alone i = Glue ℕ (λ { (i = i0) → (ℕ , idEquiv ℕ) ; (i = i1) → (ℕ , idEquiv ℕ) })
