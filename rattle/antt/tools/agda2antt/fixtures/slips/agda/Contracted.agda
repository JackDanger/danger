-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A lemma whose own signature keeps its binders hidden, given where a type asks for the same
-- hidden binders nested inside it: Agda stores the value eta-contracted (the bare lemma). The
-- converter prints every hidden binder that is not in a declaration's own signature as an
-- explicit one, so it must expand the value into a λ again.
module Contracted where

open import Base

lemma : {n : ℕ} → n ≡ n
lemma = refl

record Stmt : Set where
  field
    every : {n : ℕ} → n ≡ n

-- as a record literal and as a copattern definition
byLiteral : Stmt
byLiteral = record { every = lemma }

byCopattern : Stmt
Stmt.every byCopattern = lemma

-- as a function's argument
use : ({n : ℕ} → n ≡ n) → zero ≡ zero
use f = f

used : zero ≡ zero
used = use lemma

-- a lemma with a visible argument first, partly applied
lemma₂ : (m : ℕ) {n : ℕ} → n ≡ n
lemma₂ m = refl

partly : Stmt
partly = record { every = lemma₂ zero }

-- the same through a pair type whose second component's type is a family applied: the hidden
-- binders show only once the family is given
record DPair (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

Stmt₂ : Set
Stmt₂ = DPair ℕ (λ _ → {n : ℕ} → n ≡ n)

pair : Stmt₂
pair = zero , lemma

nested : DPair ℕ (λ _ → DPair ℕ (λ _ → {n : ℕ} → n ≡ n))
nested = zero , (zero , lemma₂ zero)

-- and what such a statement is for: its proof, used at a number
at-one : suc zero ≡ suc zero
at-one = DPair.snd pair {suc zero}

-- two hidden binders, whose order shows in the type
data Pair2 : ℕ → ℕ → Set where
  mk2 : (a b : ℕ) → Pair2 a b

two : {a b : ℕ} → Pair2 a b
two {a} {b} = mk2 a b

useTwo : ({a b : ℕ} → Pair2 a b) → Pair2 zero (suc zero)
useTwo f = f

usedTwo : Pair2 zero (suc zero)
usedTwo = useTwo two

-- a data constructor's field, with the data type stated and as a function's argument
data Box : Set where
  box : ({n : ℕ} → n ≡ n) → Box

boxed : Box
boxed = box lemma

unbox : Box → zero ≡ zero
unbox (box f) = f

unboxed : zero ≡ zero
unboxed = unbox (box lemma)

-- a record literal as a function's argument
useStmt₂ : Stmt₂ → ℕ
useStmt₂ s = DPair.fst s

usedStmt₂ : ℕ
usedStmt₂ = useStmt₂ (suc zero , lemma)

-- the lemma under a visible λ
record After : Set where
  field
    later : ℕ → {n : ℕ} → n ≡ n

after : After
after = record { later = λ m → lemma }

-- the hidden binders behind a definition
AllRefl : Set
AllRefl = {n : ℕ} → n ≡ n

record Behind : Set where
  field
    all : AllRefl

behind : Behind
behind = record { all = lemma }

-- an instance binder
lemmaᵢ : {{n : ℕ}} → n ≡ n
lemmaᵢ = refl

record Inst : Set where
  field
    inst : {{n : ℕ}} → n ≡ n

instd : Inst
instd = record { inst = lemmaᵢ }

-- a record of a module with a parameter
module M (X : Set) where
  record R : Set where
    field
      rf : {n : ℕ} → X → n ≡ n

  lemX : {n : ℕ} → X → n ≡ n
  lemX x = refl

  inM : R
  inM = record { rf = lemX }

outM : M.R Bool
outM = record { rf = M.lemX Bool }

usedTwo-it : usedTwo ≡ mk2 zero (suc zero)
usedTwo-it = refl

usedStmt₂-it : usedStmt₂ ≡ suc zero
usedStmt₂-it = refl

unboxed-it : unboxed ≡ refl
unboxed-it = refl
