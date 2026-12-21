-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module HelperNamesOp where
open import Base

plus : ℕ → ℕ → ℕ
plus zero n = n
plus (suc m) n = suc (plus m n)

both : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ
both f g n = plus (f n) (g n)

record Rec (f : ℕ → ℕ) : Set where
  field
    λ₀ : ℕ → ℕ
    other : ℕ
open Rec

-- As 'self' of HelperNames, with a prefix operator whose name parts join to 'self': the
-- converter names an operator's folded λs by its name parts, 'self-λ₀', while the operator's
-- own name is 'self_'; so the block's word is primed here too: 'self′-λ₀'.
self_ : ℕ → Rec (λ { zero → suc zero ; (suc m) → m })
λ₀ (self n) = λ _ → zero
other (self n) = both (λ { zero → suc zero ; (suc m) → m }) (λ { zero → suc zero ; (suc m) → m }) n

self-it : other (self zero) ≡ suc (suc zero)
self-it = refl
