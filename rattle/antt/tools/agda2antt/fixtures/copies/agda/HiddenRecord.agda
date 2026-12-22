-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Copies whose record argument is hidden or an instance argument, after a neighbor of the record's
-- own type. In HH, VH and II the λ of the stored clause has the visibility of the next binder, so
-- nothing in the clause shows that a parameter is left out.
module HiddenRecord where

open import Base

record Box (X : Set) : Set where
  constructor box
  field get : X

module D (B : Set) where
  module HH {a : Box (Box B → B)} {b : Box B} where
    open Box b public
  module VH (a : Box (Box B → B)) {b : Box B} where
    open Box b public
  module II ⦃ a : Box (Box B → B) ⦄ ⦃ b : Box B ⦄ where
    open Box b public
  module HI {a : Box (Box B → B)} ⦃ b : Box B ⦄ where
    open Box b public
  module Inst (a : Box (Box B → B)) where
    open Box ⦃ ... ⦄ public

module Re (n : ℕ) where
  open D ℕ public

one two : ℕ
one = suc zero
two = suc one

fa : Box (Box ℕ → ℕ)
fa = box (λ _ → two)

b1 : Box ℕ
b1 = box one

v1 v2 v3 v4 v5 : ℕ
v1 = Re.HH.get {zero} {fa} {b1}
v2 = Re.VH.get {zero} {fa} {b1}
v3 = Re.II.get {zero} ⦃ fa ⦄ ⦃ b1 ⦄
v4 = Re.HI.get {zero} {fa} ⦃ b1 ⦄
v5 = Re.Inst.get {zero} {fa} ⦃ b1 ⦄

v1-is : v1 ≡ one
v1-is = refl

v2-is : v2 ≡ one
v2-is = refl

v3-is : v3 ≡ one
v3-is = refl

v4-is : v4 ≡ one
v4-is = refl

v5-is : v5 ≡ one
v5-is = refl
