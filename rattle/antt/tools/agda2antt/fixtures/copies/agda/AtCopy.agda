-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Applied at an argument that is itself a copy.
module AtCopy where

open import Base
import Param
private module N = Param ℕ
private module L = Param N.List

nested : L.List
nested = (zero N.∷ N.[]) L.∷ L.[]

lengths : L.List → N.List
lengths L.[]       = N.[]
lengths (x L.∷ xs) = N.length x N.∷ lengths xs

lengths-nested : N.length (lengths nested) ≡ suc zero
lengths-nested = refl
