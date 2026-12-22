-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Named modules that nothing else in the file needs.
module Above where

open import Base hiding (one)

step : ℕ
step = two

module Scale where
  data Size : Set where
    small large : Size

  weight : Size → ℕ
  weight small = step
  weight large = plus step three

  module Deep where
    nested : ℕ
    nested = suc (weight large)

  nested-is : Deep.nested ≡ plus three three
  nested-is = refl

  one : ℕ
  one = plus Base.one Deep.nested

weight : ℕ
weight = step

Scale : ℕ → ℕ
Scale n = plus n weight

module Few where
  a b : ℕ
  a = Base.one
  b = suc a

module Above where
  own : ℕ
  own = Scale Few.b

own-is : Above.own ≡ plus two two
own-is = refl
