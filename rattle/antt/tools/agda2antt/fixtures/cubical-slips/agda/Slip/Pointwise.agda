-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Slip.Pointwise where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base
open import Slip.PointwiseDep

five : ℕ → ℕ
five n = f.pointwise n

gg : ℕ → ℕ
gg zero = five zero
gg (suc n) = n

-- A path between functions given by clauses on the function's argument: the converter makes a
-- private definition that takes the argument before the dimension, for which 'f-pointwise' is
-- the first name it would take; the imported 'f.pointwise' is spelled so.
f : gg ≡ gg
f i zero = five zero
f i (suc n) = n

test-f : f i0 zero ≡ suc (suc (suc (suc (suc zero))))
test-f = refl

-- A use of the import that is emitted after the helper's declaration.
use : ℕ
use = f.pointwise zero

test-use : use ≡ suc (suc (suc (suc (suc zero))))
test-use = refl
