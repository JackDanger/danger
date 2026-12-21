-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Functions over a type with an infinitary constructor whose recursive call, made through that
-- constructor's function-valued field, changes an argument AFTER the matched one. The converter
-- writes such a function as one 'elim', whose motive must then take the later arguments.
module LaterArg where

open import Base

data W : Set where
  leaf : W
  node : (ℕ → W) → W

-- the accumulator grows along the branch at zero
depth : W → ℕ → ℕ
depth leaf     acc = acc
depth (node f) acc = depth (f zero) (suc acc)

data Vec (A : Set) : ℕ → Set where
  nil  : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

-- two later arguments, one hidden, the other's type depending on it
path : W → {n : ℕ} → Vec ℕ n → ℕ
path leaf     {n} v = n
path (node f) {n} v = path (f n) (cons n v)

-- a later argument whose TYPE depends on the matched variable
data Tag (w : W) : Set where
  tag : Tag w

walk : (w : W) → Tag w → ℕ → ℕ
walk leaf     t n = n
walk (node f) t n = walk (f zero) tag (suc n)

-- the later argument stays the clause's own: the motive stays as it was
same : W → ℕ → ℕ
same leaf     acc = acc
same (node f) acc = suc (same (f acc) acc)

two : W
two = node (λ _ → node (λ _ → leaf))

depth-is : depth two zero ≡ suc (suc zero)
depth-is = refl

path-is : path two nil ≡ suc (suc zero)
path-is = refl

same-is : same two zero ≡ suc (suc zero)
same-is = refl

walk-is : walk two tag zero ≡ suc (suc zero)
walk-is = refl
