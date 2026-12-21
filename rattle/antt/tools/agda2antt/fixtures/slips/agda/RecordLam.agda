-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Inline pattern-matching λs over a declared record's constructor, 'λ { (a , b) → … }': antt's
-- records have η, so the converter binds one name and reads the fields by projections, as it
-- does for a clause's record pattern (RecordPat).
module RecordLam where
open import Base

infixr 4 _,_
record Σ′ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ′

_×′_ : Set → Set → Set
A ×′ B = Σ′ A (λ _ → B)

infixr 5 _∷_
data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

map : {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

-- an inline pattern-matching λ over a declared record's constructor
sums : List (ℕ ×′ ℕ) → List ℕ
sums = map (λ { (a , b) → plus a b })

-- a nested pattern, in a λ whose body also uses a variable of the enclosing clause
sums3 : ℕ → List (ℕ ×′ (ℕ ×′ ℕ)) → List ℕ
sums3 k = map (λ { (a , b , c) → plus k (plus a (plus b c)) })

swap : {A B : Set} → A ×′ B → B ×′ A
swap = λ { (a , b) → b , a }

sums-it : sums ((suc zero , suc zero) ∷ (zero , suc zero) ∷ []) ≡ (suc (suc zero) ∷ suc zero ∷ [])
sums-it = refl

sums3-it : sums3 (suc zero) ((suc zero , zero , suc zero) ∷ []) ≡ (suc (suc (suc zero)) ∷ [])
sums3-it = refl

-- such a λ inside a where-helper that is put back under a clause which binds a record pattern
-- itself: the λ's binder must keep off the clause's (Capture)
_++_ : {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

capl : ℕ ×′ ℕ → List (ℕ ×′ ℕ) → List ℕ
capl (a , b) [] = []
capl (a , b) (x ∷ xs) = go x
  where
  go : ℕ ×′ ℕ → List ℕ
  go y = map (λ { (c , d) → plus a (plus c d) }) (y ∷ []) ++ capl (a , b) xs

capl-it : capl (suc zero , zero) ((zero , zero) ∷ []) ≡ (suc zero ∷ [])
capl-it = refl
