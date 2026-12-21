-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A module application inside a type and inside a term.
module LetOpen where

open import Base
import Param

T : Set
T = let open Param ℕ using (List) in List

t : T
t = let open Param ℕ in zero ∷ []

length-t : (let open Param ℕ in length t) ≡ suc zero
length-t = refl
