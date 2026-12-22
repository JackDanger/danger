-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Inside a record declaration a later field's type refers to an earlier FIELD by its bare name,
-- so a binder there must not print like a field. 'c' has an unnamed λ binder (which would print
-- 'x') over a reference to the field x: printed 'λ x. x' it would be the identity, not the
-- constant function, and antt would admit that record. 'mk' has a 'refl' that fits the right
-- type only.
module FieldBinder where

open import Base

record R : Set where
  field
    x : ℕ
    c : (λ (_ : ℕ) → x) ≡ (λ (_ : ℕ) → suc zero)

mk : R
mk = record { x = suc zero ; c = refl }

-- a binder that the source itself spells like an earlier field
record S : Set where
  field
    y : ℕ
    d : (λ (y : ℕ) → y) ≡ (λ (w : ℕ) → w)
    e : y ≡ zero

ms : S
ms = record { y = zero ; d = refl ; e = refl }
