-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A function of a module with parameters whose first own argument is a record of that module:
-- Agda treats it as projection-like and drops the module's parameters from every call of it,
-- also from a call through an applied copy of the inner module.
module Dropped where

open import Base

module Param (Name : Set) (same : Name → Name → Bool) where

  record Ops : Set where
    field
      pick : Name → Name

  module DeclOps (ops : Ops) where

    recName : Name → Name
    recName n = Ops.pick ops n

    presentAt : Name → Name
    presentAt n = recName (recName n)

  module Use (ops : Ops) where
    open DeclOps ops

    twice : Name → Name
    twice n = presentAt (recName n)

sameℕ : ℕ → ℕ → Bool
sameℕ zero zero = true
sameℕ _    _    = false

open Param ℕ sameℕ

sucOps : Ops
sucOps = record { pick = suc }

twice-it : Use.twice sucOps zero ≡ suc (suc (suc zero))
twice-it = refl

-- the same through a record opened from a module with fewer parameters (DroppedBlock)
import DroppedDecl
import DroppedBlock

sucOps′ : DroppedDecl.NameOps ℕ
sucOps′ = record { pick = suc }

-- (a call of presentAt itself from out here, at a closed record of the ORIGINAL type, would
-- have its second parameter written nowhere in Agda's term, so the equation goes through
-- runAt, which keeps its parameters)
present-it : DroppedBlock.runAt ℕ sameℕ zero sucOps′ ≡ suc (suc zero)
present-it = refl
