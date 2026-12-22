-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- As Dropped, with a HIDDEN module parameter before the visible one: Agda drops both from every
-- call of the projection-like function, and the converter writes both back.
module DroppedHidden where

open import Base

module Param {Name : Set} (tag : Name) where

  record Ops : Set where
    field
      pick : Name → Name

  module DeclOps (ops : Ops) where

    recName : Name → Name
    recName n = Ops.pick ops n

    twice : Name → Name
    twice n = recName (recName n)

  module Use (ops : Ops) where
    open DeclOps ops

    thrice : Name → Name
    thrice n = twice (recName n)

open Param {Name = ℕ} zero

sucOps : Ops
sucOps = record { pick = suc }

thrice-it : Use.thrice sucOps zero ≡ suc (suc (suc zero))
thrice-it = refl
