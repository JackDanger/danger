-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --erasure #-}
-- The mark of erasure, which antt does not have either. Under --erasure Agda itself takes the
-- parameters in a constructor's and a field's type for erased: that is no mark of the source's, and
-- the declarations marked "whole" must come out whole.
module LeftOutErased where
open import Base

data W : Set where
  w0 : (@0 n : ℕ) → W

-- Agda refuses 'x : E ; x = gone'
data E : Set where
  kept : E
  @0 gone : E

data ErasedParameter (@0 n : ℕ) : Set where
  p0 : ErasedParameter n

record R : Set where
  field
    @0 x : ℕ
    y : ℕ

-- An erased record. The dump shows the mark on the record's constructor.
record @0 ErasedRecord : Set where
  constructor mk
  field z : ℕ

f : (@0 n : ℕ) → ℕ
f _ = zero

-- hidden, and antt could infer it: it stays hidden in the text
data Ix : ℕ → Set where
  ix : (n : ℕ) → Ix n

hidden : {@0 n : ℕ} → Ix n → ℕ
hidden _ = zero

hyp : ((@0 n : ℕ) → ℕ) → ℕ
hyp h = h zero

T : Set
T = (@0 n : ℕ) → ℕ

-- a level has no binder in antt's text
erasedLevel : {@0 ℓ : Level} → Set ℓ → Set ℓ
erasedLevel A = A

-- whole
data Box {ℓ : Level} (A : Set ℓ) : Set ℓ where
  box : A → Box A

-- whole
unbox : {ℓ : Level} {A : Set ℓ} → Box A → A
unbox (box a) = a

-- whole
record Pair (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

-- whole
swap : {A B : Set} → Pair A B → Pair B A
swap p = Pair.snd p , Pair.fst p

-- whole
e1 : unbox (box zero) ≡ zero
e1 = refl

-- whole: the parameter varies, so it is printed as an index (fixtures/slips, VariedParameter), and the
-- binder that each constructor gets for it has no mark but Agda's own
data Fm (n : ℕ) : Set where
  atom : Fm n
  all  : Fm (suc n) → Fm n
