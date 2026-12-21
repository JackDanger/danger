-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Recursive functions that match on a computed value by 'with': Agda lifts the with-function to
-- the top level over the clause's variables (those the scrutinee needs first, then the
-- scrutinee, then the rest), and the two call each other.
module WithHelper where

open import Base

data Maybe (A : Set) : Set where
  nothing : Maybe A
  just    : A → Maybe A

data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

filterMap : {A B : Set} → (A → Maybe B) → List A → List B
filterMap f [] = []
filterMap f (a ∷ as) with f a
... | nothing = filterMap f as
... | just b  = b ∷ filterMap f as

-- an accumulator before the matched argument: the scrutinee does not need it, so Agda puts it
-- behind the scrutinee, and the with-function's binders are the clause's in another order
isZero : ℕ → Bool
isZero zero    = true
isZero (suc n) = false

countZ : ℕ → List ℕ → ℕ
countZ acc []       = acc
countZ acc (x ∷ xs) with isZero x
... | true  = countZ (suc acc) xs
... | false = countZ acc xs

-- with-clauses written out, naming the clause's variables afresh
countZ′ : ℕ → List ℕ → ℕ
countZ′ acc []       = acc
countZ′ acc (x ∷ xs) with isZero x
countZ′ n (y ∷ ys) | true  = countZ′ (suc n) ys
countZ′ n (y ∷ ys) | false = countZ′ n ys

-- a with-function that is in the clause's own order already (the matched value needs every
-- variable of the clause, so nothing is re-ordered), with-clauses naming the variable afresh
downZ : ℕ → ℕ
downZ zero    = zero
downZ (suc n) with isZero n
downZ (suc m) | true  = zero
downZ (suc m) | false = suc (downZ m)

keepZero : ℕ → Maybe ℕ
keepZero zero    = just zero
keepZero (suc n) = nothing

filterMap-it : filterMap keepZero (zero ∷ (suc zero ∷ (zero ∷ []))) ≡ (zero ∷ (zero ∷ []))
filterMap-it = refl

countZ-it : countZ zero (zero ∷ (suc zero ∷ (zero ∷ []))) ≡ suc (suc zero)
countZ-it = refl

countZ′-it : countZ′ zero (zero ∷ (suc zero ∷ (zero ∷ []))) ≡ suc (suc zero)
countZ′-it = refl

downZ-it : downZ (suc (suc (suc zero))) ≡ suc (suc zero)
downZ-it = refl
