-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module HelperNamesBody where
open import Base

plus : ℕ → ℕ → ℕ
plus zero n = n
plus (suc m) n = suc (plus m n)

both : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ
both f g n = plus (f n) (g n)

record Rec : Set where
  field
    λ₀ : ℕ → ℕ
    other : ℕ
open Rec

-- As 'self' of HelperNames, with the twice-used λ in a field's body only: the where block is
-- made first and names the field's value 'self-λ₀', and the folded λ, named while the fields
-- are rendered, takes the next number, 'self-λ₁'.
self : ℕ → Rec
self n .λ₀ = λ _ → zero
self n .other = both (λ { zero → suc zero ; (suc m) → m }) (λ { zero → suc zero ; (suc m) → m }) n

self-it : other (self zero) ≡ suc (suc zero)
self-it = refl
