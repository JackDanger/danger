-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A declared record with NO fields: a declaration like any other for antt (its element is
-- 'record {  }', its pattern binds and splits nothing, and it has η)
module EmptyRecord where
open import Base

record One : Set where
  constructor one

-- the element, by its constructor
el : One
el = one

-- a pattern on the constructor binds nothing
pick : One → ℕ → ℕ
pick one n = suc n

pick-it : pick el (suc zero) ≡ suc (suc zero)
pick-it = refl

-- η: every element is the constructor
eta : (x : One) → x ≡ one
eta x = refl

-- with a parameter. No equation 'untag tag ≡ zero' here: nothing in 'tag' fixes A, and the
-- converter drops the hidden argument A at a call, expecting the visible argument's type to fix it
record Tag (A : Set) : Set where
  constructor tag

untag : {A : Set} → Tag A → ℕ
untag tag = zero
