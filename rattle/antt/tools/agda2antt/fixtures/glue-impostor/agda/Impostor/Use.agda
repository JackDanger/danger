-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Impostor.Use where

open import Cubical.Foundations.Prelude
import Cubical.Foundations.Equiv.Base as E
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Core.Glue
open import Cubical.Data.Nat.Base
import Impostor.Dep as D

-- Both faces are the library's identity equivalence: antt's V.
honest : ℕ ≡ ℕ
honest i = Glue ℕ (λ { (i = i0) → (ℕ , E.idEquiv ℕ) ; (i = i1) → (ℕ , E.idEquiv ℕ) })

-- The i = i1 face is the other module's idEquiv: not V's shape.
impostor : ℕ ≡ ℕ
impostor i = Glue ℕ (λ { (i = i0) → (ℕ , E.idEquiv ℕ) ; (i = i1) → (ℕ , D.idEquiv ℕ) })

-- The i = i1 face's equivalence is a FUNCTION, the second component of q, applied to a pair
-- whose own second component is the library's idEquiv. Agda hands 'q .snd x' over as the
-- projection applied to q and to x: not the second component of a literal pair.
applied : (q : Σ ℕ (λ _ → Σ Type (λ T → T ≃ T) → ℕ ≃ ℕ)) → ℕ ≡ ℕ
applied q i = Glue ℕ (λ { (i = i0) → (ℕ , E.idEquiv ℕ) ; (i = i1) → (ℕ , q .snd (ℕ , E.idEquiv ℕ)) })

-- unglue over the impostor's Glue is not antt's vproj either.
ungl : (i : I) → impostor i → ℕ
ungl i g = unglue (i ∨ ~ i) g
