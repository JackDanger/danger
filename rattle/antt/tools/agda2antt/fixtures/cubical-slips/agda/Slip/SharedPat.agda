-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
module Slip.SharedPat where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base

-- The sharing pass (src/emit/share.rs) beside a pattern-matching λ over Agda's built-in Σ. The
-- converter writes such a λ with its pattern's text as the binder, 'λ (a , b). …': one string
-- that binds two names, and the pass must take it for both (the README's entry SharedPat)
spread : ℕ → ℕ → ℕ → ℕ → Σ ℕ (λ _ → ℕ)
spread a b c d = (a + (b + c)) , (d + (c + b))

ap : (Σ ℕ (λ _ → ℕ) → ℕ) → Σ ℕ (λ _ → ℕ) → ℕ
ap f t = f t

ap₂ : (Σ (Σ ℕ (λ _ → ℕ)) (λ _ → ℕ) → ℕ) → Σ (Σ ℕ (λ _ → ℕ)) (λ _ → ℕ) → ℕ
ap₂ f t = f t

-- the pattern binds what the call mentions: the call stays under the λ
inside : ℕ → ℕ
inside x = ap (λ { (a , b) → let (p , q) = spread (suc (suc (suc a))) (suc (suc (suc b))) (a + suc b) (b + suc a) in p + q }) (x , suc x)

-- a = 0, b = 1: spread 3 4 2 2 = 9 , 8
test-inside : inside zero ≡ suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))))))
test-inside = refl

-- the pattern binds a name r that its body does not use, of the call's own type, and the call
-- mentions nothing that the pattern binds: the call is bound above the λ, under a name that is
-- not r
outside : ℕ → ℕ → ℕ
outside x y = ap₂ (λ { (r , b) → let (p , q) = spread (suc (suc (suc x))) (suc (suc (suc y))) (x + suc y) (y + suc x) in (p + q) + b }) ((suc zero , suc zero) , suc zero)

-- spread 3 3 1 1 = 7 , 5, and b = 1 (with the pattern's r read for the call: (1 + 1) + 1 = 3)
test-outside : outside zero zero ≡ suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))
test-outside = refl
