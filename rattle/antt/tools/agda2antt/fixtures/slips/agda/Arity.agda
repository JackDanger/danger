-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Clauses that take more arguments than the declared type shows, because the type ends in a
-- defined name that unfolds to a function type. Where one clause has a variable at such an
-- argument and another matches on it, the clauses must still be printed with the same arguments.
module Arity where

open import Base

data Bits : Set where
  []  : Bits
  _∷_ : Bool → Bits → Bits

Pat : Set
Pat = ℕ → Bool

lookupP : Bits → Pat
lookupP []       i       = true
lookupP (b ∷ bs) zero    = b
lookupP (b ∷ bs) (suc i) = lookupP bs i

lookupP-it : lookupP (false ∷ (true ∷ [])) (suc zero) ≡ true
lookupP-it = refl

-- two arguments more than the type shows: a match on the first of them, and on the last
Pat2 : Set
Pat2 = ℕ → ℕ → Bool

look2 : Bits → Pat2
look2 []       i       j = true
look2 (b ∷ bs) zero    j = b
look2 (b ∷ bs) (suc i) j = look2 bs i j

look3 : Bits → Pat2
look3 []       i j       = true
look3 (b ∷ bs) i zero    = b
look3 (b ∷ bs) i (suc j) = look3 bs i j

-- an absurd clause beside them: it is padded to the arguments the others are printed with
data ⊥ : Set where

NonEmpty : Bits → Set
NonEmpty []       = ⊥
NonEmpty (b ∷ bs) = Bool

lookupM : (bs : Bits) → NonEmpty bs → Pat
lookupM []             ()
lookupM (b ∷ [])       _ i       = b
lookupM (b ∷ (c ∷ bs)) _ zero    = c
lookupM (b ∷ (c ∷ bs)) _ (suc i) = b

look2-it : look2 (false ∷ (true ∷ [])) (suc zero) zero ≡ true
look2-it = refl

look3-it : look3 (false ∷ (true ∷ [])) zero (suc zero) ≡ true
look3-it = refl

lookupM-it : lookupM (false ∷ (true ∷ [])) true zero ≡ true
lookupM-it = refl
