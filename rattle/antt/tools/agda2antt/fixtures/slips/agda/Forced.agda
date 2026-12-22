-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Matches on arguments that a data type's indices determine. With Agda's forcing analysis on
-- (its default) Agda moves such a match onto the index and dots the constructor's argument; the
-- converter runs Agda with --no-forcing, under which the match stays where it was written.
module Forced where

open import Base

data Fin : ℕ → Set where
  fzero : {n : ℕ} → Fin (suc n)
  fsuc  : {n : ℕ} → Fin n → Fin (suc n)

-- a constructor pattern at a HIDDEN field that the index determines
isZ : {n : ℕ} → Fin n → ℕ
isZ (fzero {zero})  = zero
isZ (fzero {suc m}) = suc zero
isZ (fsuc i)        = zero

-- the right-hand side names what that pattern bound
pred? : {n : ℕ} → Fin n → ℕ
pred? (fzero {zero})  = zero
pred? (fzero {suc m}) = m
pred? (fsuc i)        = zero

-- the same inside the cases of a pattern-matching λ
data SomeFin : Set where
  some : {n : ℕ} → Fin n → SomeFin

which : SomeFin → ℕ
which = λ { (some (fzero {zero})) → zero ; (some (fzero {suc m})) → suc m ; (some (fsuc i)) → zero }

-- the same at a VISIBLE field
data Tag : ℕ → Set where
  tag : (a : ℕ) → Bool → Tag a

untag : {a : ℕ} → Tag a → ℕ
untag (tag a b) = a

isZ-it : isZ (fzero {suc zero}) ≡ suc zero
isZ-it = refl

pred?-it : pred? (fzero {suc (suc zero)}) ≡ suc zero
pred?-it = refl

untag-it : untag (tag (suc zero) true) ≡ suc zero
untag-it = refl

which-it : which (some (fzero {suc zero})) ≡ suc zero
which-it = refl
