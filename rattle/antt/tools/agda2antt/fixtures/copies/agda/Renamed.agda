-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- using and renaming change the names in scope, not the copies Agda makes.
module Renamed where

open import Base
open import Param Bool using (List; []; Pair) renaming (_∷_ to _,,_; length to len; mkPair to _&_)

bits : List
bits = true ,, (false ,, [])

len-bits : len bits ≡ suc (suc zero)
len-bits = refl

both : Pair
both = true & false
