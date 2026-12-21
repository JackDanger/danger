-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- a module WITH A PARAMETER: a name imported from it by module application is a copy
module Par (A : Set) where
open import Base

-- the name: 'Same n' is 'n ≡ n'
Same : ℕ → Set
Same n = n ≡ n
