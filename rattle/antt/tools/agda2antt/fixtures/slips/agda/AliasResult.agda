-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- eqList's declared result type, Cmp (List A), is a name for a function type, so its clauses match
-- two arguments past the signature's binders; its recursive call stands under a 'with'. The
-- converter finds the matched argument's position in the signature with that type unfolded.
module AliasResult where
open import Base

infixr 5 _∷_
data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

-- a name for a function type
Cmp : Set → Set
Cmp A = A → A → Bool

eqℕ : Cmp ℕ
eqℕ zero    zero    = true
eqℕ zero    (suc _) = false
eqℕ (suc _) zero    = false
eqℕ (suc m) (suc n) = eqℕ m n

eqList : {A : Set} → Cmp A → Cmp (List A)
eqList c []       []       = true
eqList c []       (y ∷ ys) = false
eqList c (x ∷ xs) []       = false
eqList c (x ∷ xs) (y ∷ ys) with c x y
... | false = false
... | true  = eqList c xs ys

eqList-it : eqList eqℕ (zero ∷ suc zero ∷ []) (zero ∷ suc zero ∷ []) ≡ true
eqList-it = refl

-- the same where antt makes the match by index equations: the third argument, which the clauses
-- bind past the declared binders, comes before the equalities in the call of the hypothesis
double : ℕ → ℕ
double zero    = zero
double (suc n) = suc (suc (double n))

isZero : ℕ → Bool
isZero zero    = true
isZero (suc _) = false

data U : ℕ → Set where
  leaf : (m : ℕ) → U (double m)
  node : {n : ℕ} → U n → U n

BoolFn : Set
BoolFn = Bool → ℕ

pick : (n : ℕ) → U n → BoolFn
pick n (leaf m) true  = m
pick n (leaf m) false = zero
pick n (node h) true  with isZero n
... | true  = pick n h false
... | false = suc (pick n h true)
pick n (node h) false = zero

pick-it : pick (suc (suc zero)) (node (node (leaf (suc zero)))) true ≡ suc (suc (suc zero))
pick-it = refl

-- the result type has one binder more than the clauses bind: the signature is unfolded only as
-- far as the clauses go, and the last argument is an ordinary application after the equalities
BoolFn2 : Set
BoolFn2 = Bool → Bool → ℕ

pick2 : (n : ℕ) → U n → BoolFn2
pick2 n (leaf m) true  = λ _ → m
pick2 n (leaf m) false = λ _ → zero
pick2 n (node h) true  = go (isZero n)
  where
  go : Bool → Bool → ℕ
  go true  = pick2 n h false
  go false = λ b → suc (pick2 n h true b)
pick2 n (node h) false = λ _ → zero

pick2-it : pick2 (suc (suc zero)) (node (node (leaf (suc zero)))) true true ≡ suc (suc (suc zero))
pick2-it = refl

-- every clause ends in a variable past the declared binders, and the recursive call stands under
-- a 'with': that variable stays a pattern (a with-function is lifted over it), where without
-- helpers such trailing variables are bound by a λ on the right
NatFn : Set
NatFn = ℕ → ℕ

lateB : (n : ℕ) → U n → NatFn
lateB n (leaf m) z = z
lateB n (node h) z with isZero n
... | true  = lateB n h (suc z)
... | false = suc (lateB n h z)

lateB-it : lateB (suc (suc zero)) (node (node (leaf (suc zero)))) zero ≡ suc (suc zero)
lateB-it = refl
