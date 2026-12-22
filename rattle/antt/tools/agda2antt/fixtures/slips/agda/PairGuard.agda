-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Matches inside a declared pair that the converter must see that antt will take (src/uncurry.rs,
-- matches_solvable and indices_solvable): a family with SEVERAL constructors at an index written as a
-- constructor, and '()' where every constructor clashes or the type computes to an empty one
module PairGuard where
open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

infixr 5 _∷_
data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ (x ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

infixr 4 _,_
record Σ′ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ′

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

data ⊥ : Set where
data ⊤ : Set where
  tt : ⊤

T : Bool → Set
T true  = ⊤
T false = ⊥

one two three four five : ℕ
one   = suc zero
two   = suc one
three = suc two
four  = suc three
five  = suc four

-- (a) 'here' and 'there' at 'y ∷ ys', inside a pair that is the function's own argument
posP : (y : ℕ) (ys : List ℕ) → Σ′ ℕ (λ y′ → y′ ∈ (y ∷ ys)) → ℕ → ℕ
posP y ys (y′ , here)    k = plus y k
posP y ys (y′ , there m) k = plus y′ (plus k k)

-- 1 + 3 = 4
posP-it : posP one (two ∷ []) (one , here) three ≡ four
posP-it = refl

-- 2 + (1 + 1) = 4
posP-it′ : posP one (two ∷ []) (two , there here) one ≡ four
posP-it′ = refl

-- (a′) the same with the component's type behind a one-clause name
Mem : ℕ → ℕ → List ℕ → Set
Mem y′ y ys = y′ ∈ (y ∷ ys)

posN : (y : ℕ) (ys : List ℕ) → Σ′ ℕ (λ y′ → Mem y′ y ys) → ℕ
posN y ys (y′ , here)    = y
posN y ys (y′ , there m) = suc (suc y′)

posN-it : posN one (two ∷ []) (two , there here) ≡ four
posN-it = refl

-- (b) the same under 'inl', with a plain clause for 'inr'
step : (y : ℕ) (ys : List ℕ) → Σ′ ℕ (λ y′ → y′ ∈ (y ∷ ys)) ⊎ ℕ → ℕ
step y ys (inl (y′ , here))    = y
step y ys (inl (y′ , there m)) = suc (suc y′)
step y ys (inr k)              = plus k k

step-it : step one (two ∷ []) (inl (two , there here)) ≡ four
step-it = refl

step-it′ : step three [] (inl (three , here)) ≡ three
step-it′ = refl

-- (c) an absurd pattern where every constructor clashes with the index
noneP : (y : ℕ) → Σ′ ℕ (λ _ → y ∈ []) → ℕ
noneP y (n , ())

-- (d) an absurd pattern at a type that a function computes from another argument of the clause
absBP : (b : Bool) → Σ′ (T b) (λ _ → ℕ) → ℕ
absBP true  (t , n)  = suc n
absBP false (() , n)

absBP-it : absBP true (tt , two) ≡ three
absBP-it = refl

-- (e) the same under 'inl', beside an equation matched by 'refl'
mib : (b : Bool) (z x : ℕ) → Σ′ (T b) (λ _ → x ≡ z) ⊎ ℕ → ℕ
mib true  z x (inl (t , refl)) = plus z z
mib false z x (inl (() , e))
mib b     z x (inr k)          = plus k x

mib-it : mib true two two (inl (tt , refl)) ≡ four
mib-it = refl

mib-it′ : mib false two three (inr two) ≡ five
mib-it′ = refl
