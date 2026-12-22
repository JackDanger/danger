-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module UseThrough where

open import Base
open import Through ℕ

one : List
one = zero ∷ []

length-one : length one ≡ suc zero
length-one = refl
