-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module UsePerm where

open import Base
open import Perm ℕ Bool

e1 : Either
e1 = inl true

e2 : Either
e2 = inr zero

b1 : Both
b1 = both false (suc zero)

r-b1 : Both.r b1 ≡ suc zero
r-b1 = refl

fromL-e2 : fromL e2 (suc zero) ≡ zero
fromL-e2 = refl

t1 : Tag true
t1 = tag true zero

untag-t1 : untag t1 ≡ zero
untag-t1 = refl

pair-r : Both.r (pair true zero) ≡ zero
pair-r = refl

inlFn-e : inlFn true ≡ e1
inlFn-e = refl

-- a copattern definition through the fields' second names
cop : Opened
o1 cop = true
o2 cop = zero

o2-cop : o2 cop ≡ zero
o2-cop = refl
