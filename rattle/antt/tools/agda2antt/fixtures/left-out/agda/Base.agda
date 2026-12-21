-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module Base where
open import Agda.Primitive public

data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x
