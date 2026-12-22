-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Constructor patterns of a declared record (not the built-in Σ) with record patterns nested
-- inside them: antt's records have eta, so the whole pattern is one variable there and its
-- variables are read through projections.
module RecordPat where

open import Base

infixr 4 _,_

record Pair (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

rotate : Pair ℕ (Pair Bool ℕ) → Pair ℕ (Pair Bool ℕ)
rotate (a , (b , c)) = c , (b , a)

third : Pair ℕ (Pair Bool ℕ) → ℕ
third (_ , (_ , c)) = c

-- two such arguments, one with a record pattern in its first field
both : Pair ℕ ℕ → Pair (Pair ℕ ℕ) Bool → ℕ
both (a , _) ((_ , d) , _) = third (a , (true , d))

rotate-it : third (rotate (zero , (true , suc zero))) ≡ zero
rotate-it = refl

both-it : both (zero , zero) ((zero , suc zero) , false) ≡ suc zero
both-it = refl
