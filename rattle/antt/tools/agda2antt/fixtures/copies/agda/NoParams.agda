-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Copies of the field of a record WITHOUT parameters, out of inner modules still to be applied: the
-- call in what Agda elaborates a copy's name to has no argument left out. In Lab the neighbor is
-- another record with a field of the same label, so the clause as Agda stores it type-checks in
-- antt too, with the neighbor's value.
module NoParams where

open import Base

record Box0 : Set where
  constructor box0
  field get0 : ℕ

record Y0 : Set where
  constructor mkY0
  field get0 : Box0 → ℕ

module D (B : Set) where
  module Inner (a : ℕ) (b : Box0) where
    open Box0 b public
  module Two (y : Box0) (c : Box0) where
    open Box0 c public
  module Lab (y : Y0) (c : Box0) where
    open Box0 c public
  module Hid (y : Box0) {c : Box0} where
    open Box0 c public
  module Alone (c : Box0) where
    open Box0 c public

module Re (n : ℕ) where
  open D ℕ public

one two three : ℕ
one = suc zero
two = suc one
three = suc two

b1 b2 : Box0
b1 = box0 one
b2 = box0 two

yy : Y0
yy = mkY0 (λ _ → three)

v1 v2 v3 v4 v5 : ℕ
v1 = Re.Inner.get0 {zero} {zero} b1
v2 = Re.Two.get0 {zero} {b1} b2
v3 = Re.Lab.get0 {zero} {yy} b1
v4 = Re.Hid.get0 {zero} {b1} {b2}
v5 = Re.Alone.get0 {zero} b2

v1-is : v1 ≡ one
v1-is = refl

v2-is : v2 ≡ two
v2-is = refl

v3-is : v3 ≡ one
v3-is = refl

v4-is : v4 ≡ two
v4-is = refl

v5-is : v5 ≡ two
v5-is = refl
