-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A module with a parameter. Applying it makes Agda copy every data type, record, constructor
-- and field declared here into the applying module (tools/agda2antt/README.md, "Module
-- applications").
module Param (A : Set) where

open import Base

-- uses the module's parameter only
data List : Set where
  []  : List
  _∷_ : A → List → List

-- a parameter of its own beside the module's, and an index
data Vec (B : Set) : ℕ → Set where
  nil  : Vec B zero
  cons : {n : ℕ} → A → B → Vec B n → Vec B (suc n)

record Pair : Set where
  constructor mkPair
  field
    fst : A
    snd : A

-- no constructors: a copy of it shows nothing of what it copies
data Empty : Set where

length : List → ℕ
length []       = zero
length (x ∷ xs) = suc (length xs)

swap : Pair → Pair
swap (mkPair a b) = mkPair b a

first : Pair → A
first p = Pair.fst p

heads : {n : ℕ} {B : Set} → Vec B (suc n) → Pair
heads (cons a b v) = mkPair a a
