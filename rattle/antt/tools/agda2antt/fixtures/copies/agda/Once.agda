-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Applied once, opened: constructor terms and patterns, a record literal, projections as
-- functions and as copatterns, an indexed copy, a constructor passed unapplied.
module Once where

open import Base
open import Param ℕ

two : List
two = zero ∷ (suc zero ∷ [])

length-two : length two ≡ suc (suc zero)
length-two = refl

p : Pair
p = mkPair zero (suc zero)

fst-swap : Pair.fst (swap p) ≡ suc zero
fst-swap = refl

copat : Pair
Pair.fst copat = zero
Pair.snd copat = suc zero

copat-is-p : first copat ≡ first p
copat-is-p = refl

tail : List → List
tail []       = []
tail (x ∷ xs) = xs

consFn : ℕ → List → List
consFn = _∷_

v : Vec Bool (suc zero)
v = cons zero true nil

heads-v : Pair.snd (heads v) ≡ zero
heads-v = refl
