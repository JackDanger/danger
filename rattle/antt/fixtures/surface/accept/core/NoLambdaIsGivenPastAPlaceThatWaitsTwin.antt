-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- reject/core/NoLambdaIsGivenPastAPlaceThatWaits.antt with `k` decided as `zero`: `?H := λ y. y` at `F zero = ℕ → ℕ`, given once `zero ≟ dbl ?k` has held.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Eq (A : Type 0) (a : A) : A → Type 0 where
  rfl : Eq A a a

abbrev F : ℕ → Type 0
F zero = ℕ → ℕ
F (suc n) = ℕ

abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev «use» : (n : ℕ) → F n → ℕ
«use» zero g = g zero
«use» (suc n) y = dbl y

data D : (n : ℕ) → F n → Type 0 where
  mk : (n : ℕ) (x : F n) → D n x

abbrev pick : (n : ℕ) → {H : F n} → (D n H → ℕ) → ℕ
pick n {H = H} f = «use» n H

abbrev good : ℕ
good = let k : ℕ = _ in let r : ℕ = pick (dbl k) (λ (z : D zero (λ y. y)). zero) in let e1 : Eq ℕ k zero = rfl in let e2 : Eq ℕ r zero = rfl in zero
