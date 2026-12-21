-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- An inner module with a parameter of the record's own type right before the record it opens:
-- types alone cannot tell which a copy's clause is about. Inner's own 'app' (a copy of R's) binds
-- both and calls R's at c, which tells src/dropped.rs that c is the record under Re and ReV.
module Neighbor where

open import Base

record Fn (A Z : Set) : Set where
  field app : (c : A) → Z

-- a record that opens its field's record publicly inside itself: R's module has an 'app' of its own
record R (A Z : Set) : Set where
  field
    fst0 : A
    inner : Fn A Z
  open Fn inner public

-- the neighbor y hidden
module D (B : Set) where
  module Inner {y : R (R B ℕ) (B → ℕ)} (c : R B ℕ) where
    open R c public

  -- the record alone: the copy under Re has as many binders left as R's app has, so nothing
  -- is left out of its clause
  module Alone (c : R B ℕ) where
    open R c public

module Re (n : ℕ) where
  open D ℕ public

-- the neighbor y visible: with y taken for the record, the copy's clause as Agda stores it
-- type-checks too (R's second parameter is a function type that takes the extra argument)
module DV (B : Set) where
  module Inner (y : R (R B ℕ) (B → ℕ)) (c : R B ℕ) where
    open R c public

module ReV (n : ℕ) where
  open DV ℕ public

one three : ℕ
one = suc zero
three = suc (suc (suc zero))

-- c0's function gives one, y0's gives three
c0 : R ℕ ℕ
c0 = record { fst0 = zero ; inner = record { app = λ _ → one } }

y0 : R (R ℕ ℕ) (ℕ → ℕ)
y0 = record { fst0 = c0 ; inner = record { app = λ _ _ → three } }

v w u : ℕ
v = Re.Inner.app zero {y0} c0 zero
w = ReV.Inner.app zero y0 c0 zero
u = Re.Alone.app zero c0 zero

v-is : v ≡ one
v-is = refl

w-is : w ≡ one
w-is = refl

u-is : u ≡ one
u-is = refl
