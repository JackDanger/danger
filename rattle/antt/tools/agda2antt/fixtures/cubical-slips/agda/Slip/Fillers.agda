-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Slip.Fillers where

open import Cubical.Foundations.Prelude

-- This module's own definitions, spelled like two of the support module's interval fillers
-- and of their type.
meet : {A : Type} → (I → A) → I → I → A
meet p i j = p i

join : {A : Type} → (I → A) → I → I → A
join p i j = p i

-- The outer 'meet' is the definition above. For 'p (i ∧ j)' the converter writes the support
-- module's filler of that name.
conn∧ : {A : Type} {x y : A} (p : x ≡ y) → (i j : I) → A
conn∧ {A = A} p i j = meet {A = A} (λ k → p (i ∧ j)) i j

conn∨ : {A : Type} {x y : A} (p : x ≡ y) → (i j : I) → A
conn∨ {A = A} p i j = join {A = A} (λ k → p (i ∨ j)) i j

-- conn∧ p i1 i0 = p (i1 ∧ i0) = p i0 = x, and conn∨ p i0 i1 = p (i0 ∨ i1) = p i1 = y.
test∧ : {A : Type} {x y : A} (p : x ≡ y) → conn∧ p i1 i0 ≡ x
test∧ p = refl

test∨ : {A : Type} {x y : A} (p : x ≡ y) → conn∨ p i0 i1 ≡ y
test∨ p = refl

-- A hidden argument spelled like a filler, which no later argument determines: the converter
-- makes it explicit and primes it.
lab : {A : Type} {x y : A} {rev : A} (p : x ≡ y) → I → A
lab p i = p (~ i)

-- lab p i0 = p (~ i0) = p i1 = y.
test~ : {A : Type} {x y : A} (p : x ≡ y) → lab {rev = x} p i0 ≡ y
test~ p = refl

-- A hidden argument spelled like a filler that stays hidden, since the next argument's type
-- determines it. Its name is a label, which cannot be changed, and the signature applies a
-- path at '~ i'.
lab-sig : {A : Type} {rev : A} (p : rev ≡ rev) (i : I) → p (~ i) ≡ p (~ i)
lab-sig p i = refl

-- A field spelled like a filler, and a later field whose type applies it at '~ i'.
record Sym {A : Type} (x y : A) : Type where
  field
    rev : x ≡ y
    flip : (i : I) → rev (~ i) ≡ rev (~ i)

mkSym : {A : Type} {x y : A} (p : x ≡ y) → Sym x y
mkSym p = record { rev = p ; flip = λ i → refl }
