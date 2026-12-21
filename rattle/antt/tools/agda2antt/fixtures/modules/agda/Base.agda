-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module Base where

data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

plus : ℕ → ℕ → ℕ
plus zero n = n
plus (suc m) n = suc (plus m n)

one two three : ℕ
one = suc zero
two = suc one
three = suc two
