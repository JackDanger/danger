-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A module applied at a record-constructor value, with a type that projects from it: Agda shows
-- the copy's types with the projection computed.
module AtValue where

open import Base

record Pr : Set where
  constructor mkPr
  field
    p1 : ℕ
    p2 : ℕ

module M (p : Pr) where
  data D : Set where
    d : Pr.p1 p ≡ zero → D

open M (mkPr zero (suc zero))

dd : D
dd = d refl
