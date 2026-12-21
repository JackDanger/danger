-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module HelperNames where
open import Base
open import HelperNamesDep

plus : ℕ → ℕ → ℕ
plus zero n = n
plus (suc m) n = suc (plus m n)

both : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ
both f g n = plus (f n) (g n)

-- The converter folds h's twice-used λ into a private definition, for which 'h-λ₀' is the
-- first name it would take; the imported 'h.λ₀' is spelled so.
h : ℕ → ℕ
h n = both (λ { zero → suc zero ; (suc m) → m }) (λ { zero → suc zero ; (suc m) → m }) (h.λ₀ n)

-- h.λ₀ zero is 3, the λ at 3 is 2, and 2 + 2 is 4.
h-it : h zero ≡ suc (suc (suc (suc zero)))
h-it = refl

-- A clause variable spelled like the name of f's folded λ.
f : (ℕ → ℕ) → ℕ → ℕ
f f-λ₀ n = both (λ { zero → suc zero ; (suc m) → m }) (λ { zero → suc zero ; (suc m) → m }) (f-λ₀ n)

-- The variable is the constant 0, the λ at 0 is 1, and 1 + 1 is 2.
f-it : f (λ _ → zero) zero ≡ suc (suc zero)
f-it = refl

-- A clause variable spelled like the SECOND name for g's λs: the first λ is used once and
-- stays inline, so the second, used twice, is renumbered to the first name.
g : (ℕ → ℕ) → ℕ → ℕ
g g-λ₁ n = plus (both (λ { zero → zero ; (suc m) → suc (suc m) }) g-λ₁ n)
                (both (λ { zero → suc zero ; (suc m) → m }) (λ { zero → suc zero ; (suc m) → m }) n)

g-it : g (λ _ → zero) zero ≡ suc (suc zero)
g-it = refl

-- A function that is itself called 'self', defined by copatterns into a record with a field
-- called 'λ₀'. For a copattern definition the converter writes a where block that names each
-- field's value by the word 'self' and the field: that would be 'self-λ₀' here, as the first
-- name of self's folded λ is (the λ stands in self's type too, where it gets its name before
-- the where block is made), so the block's word is primed: 'self′-λ₀'.
record Rec (f : ℕ → ℕ) : Set where
  field
    λ₀ : ℕ → ℕ
    other : ℕ
open Rec

self : ℕ → Rec (λ { zero → suc zero ; (suc m) → m })
self n .λ₀ = λ _ → zero
self n .other = both (λ { zero → suc zero ; (suc m) → m }) (λ { zero → suc zero ; (suc m) → m }) n

-- The λ at 0 is 1, and 1 + 1 is 2.
self-it : other (self zero) ≡ suc (suc zero)
self-it = refl
