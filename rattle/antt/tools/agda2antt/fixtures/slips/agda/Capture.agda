-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A clause that matches a declared record's pattern binds one name, 'r', and reads the pattern's
-- variables '(r .fst)', '(r .snd)'. A where-helper or with-function that calls the parent back is
-- put back under that clause: no binder of the helper (its own record pattern, a variable the
-- source calls r, a binder of its signature) may be called 'r' again, or it captures the parent's.
module Capture where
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

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

cape : ℕ ×′ ℕ → List (ℕ ×′ ℕ) → List ℕ
cape (a , b) [] = []
cape (a , b) (x ∷ xs) = go x
  where
  go : ℕ ×′ ℕ → List ℕ
  go (c , d) = plus a (plus c d) ∷ cape (a , b) xs

-- (with the binder captured, 'a' would read the helper's own first component: zero, not one)
cape-it : cape (suc zero , zero) ((zero , zero) ∷ []) ≡ (suc zero ∷ [])
cape-it = refl

-- an ordinary variable that the source calls r
capv : ℕ ×′ ℕ → List (ℕ ×′ ℕ) → List ℕ
capv (a , b) [] = []
capv (a , b) (x ∷ xs) = go x
  where
  go : ℕ ×′ ℕ → List ℕ
  go r = plus a (fst r) ∷ capv (a , b) xs

capv-it : capv (suc zero , zero) ((zero , zero) ∷ []) ≡ (suc zero ∷ [])
capv-it = refl

-- a binder named r in the helper's signature, whose type also mentions the parent's 'a'
caps : ℕ ×′ ℕ → List (ℕ ×′ ℕ) → List ℕ
caps (a , b) [] = []
caps (a , b) (x ∷ xs) = go x refl
  where
  go : (r : ℕ ×′ ℕ) → (plus a (fst r) ≡ plus a (fst r)) → List ℕ
  go (c , d) e = plus a (plus c d) ∷ caps (a , b) xs

caps-it : caps (suc zero , zero) ((zero , zero) ∷ []) ≡ (suc zero ∷ [])
caps-it = refl

-- a with-function
dup : ℕ → ℕ ×′ ℕ
dup n = n , n

capw : ℕ ×′ ℕ → List ℕ → List ℕ
capw (a , b) [] = []
capw (a , b) (x ∷ xs) with dup x
... | (c , d) = plus a (plus c d) ∷ capw (a , b) xs

capw-it : capw (suc zero , zero) (zero ∷ []) ≡ (suc zero ∷ [])
capw-it = refl
