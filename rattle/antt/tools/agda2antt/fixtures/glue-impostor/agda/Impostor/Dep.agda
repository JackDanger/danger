-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Impostor.Dep where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Data.Nat.Base

-- Another module's definition that is merely CALLED idEquiv: some equivalence of ℕ with
-- itself, which nothing says is the identity.
postulate
  idEquiv : (A : Type) → ℕ ≃ ℕ
