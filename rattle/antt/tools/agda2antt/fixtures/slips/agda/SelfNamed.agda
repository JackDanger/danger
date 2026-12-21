-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- The converter writes a copattern definition with a where block that binds 'self-f' for every
-- field f; the definition 'a' of a module called 'self' is spelled 'self-a' too. The block would
-- capture it ('self-b = self-a' would read the field a), so the block's word is primed:
-- 'self′-b = self-a'. 'g-it' states Agda's value.
module SelfNamed where

open import Base

record R : Set where
  field
    a : ℕ
    b : ℕ

module self where
  a : ℕ
  a = suc (suc zero)

g : ℕ → R
R.a (g y) = zero
R.b (g y) = self.a

g-it : R.b (g zero) ≡ suc (suc zero)
g-it = refl
