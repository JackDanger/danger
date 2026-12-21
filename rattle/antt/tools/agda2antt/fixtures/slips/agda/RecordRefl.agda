-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- 'refl' inside a declared record's pair pattern under a 'with': antt's records have no
-- constructor patterns, and 'refl' must refine the clause, so the converter gives the
-- with-function the pair's components as separate arguments (src/uncurry.rs).
module RecordRefl where
open import Base

infixr 4 _,_
record Σ′ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ′

double : ℕ → ℕ
double zero    = zero
double (suc n) = suc (suc (double n))

-- a pair of a number, a second number and a proof that the double of the first is y
Inv : ℕ → Set
Inv y = Σ′ ℕ (λ x → Σ′ ℕ (λ _ → double x ≡ y))

inv-zero : Inv zero
inv-zero = zero , zero , refl

inv-two : Inv (suc (suc zero))
inv-two = suc zero , zero , refl

-- the shape: a 'with' on a pair, and 'refl' inside the pair pattern; the result is a number
half : {y : ℕ} → Inv y → ℕ
half w with w
... | u , p , refl = u

half-it : half inv-two ≡ suc zero
half-it = refl

-- the same with a goal that depends on y, which 'refl' refines to 'double u'
again : {y : ℕ} (w : Inv y) → double (half w) ≡ y
again w with w
... | u , p , refl = refl

-- the matched component's index is not a variable but unfolds, by the same constructor on both
-- sides, down to variables: 'refl' against 'just v ≡ just y' (an equality has one constructor,
-- so no other case is left to refute, and 'just' belongs to a data type without indices)
data Maybe (A : Set) : Set where
  nothing : Maybe A
  just    : A → Maybe A

Pre : ℕ → ℕ → Set
Pre v y = Σ′ ℕ (λ _ → just v ≡ just y)

unjust : {v y : ℕ} → Pre v y → v ≡ y
unjust w with w
... | u , refl = refl

unjust-it : unjust {suc zero} {suc zero} (zero , refl) ≡ refl
unjust-it = refl
