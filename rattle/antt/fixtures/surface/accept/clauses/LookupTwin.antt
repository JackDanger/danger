-- expect: accept
-- nf: picked
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- `lookup` on a vector by a `Fin` index: the `nil` case has its absurd clause, `lookup nil i = elim i [ ]`, the remedy of reject/clauses/Lookup
-- (matches §3.8, §4.8), and the recursive call is structural through the match on the vector. `depth` recurses through a match at an
-- index that is no variable.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  nil  : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)

abbrev lookup : {A : Type 0} {n : ℕ} → Vec A n → Fin n → A
lookup nil i = elim i [ ]
lookup (cons x xs) fz = x
lookup {A} (cons {n = m} x xs) (fs {n = m'} i) = lookup {A = A} {n = m} xs i

data D : ℕ → Type 0 where
  d0 : D (suc zero)
  ds : {m : ℕ} → D (suc m) → D (suc (suc m))

abbrev depth : (n : ℕ) → D (suc n) → ℕ
depth n d0 = zero
depth n (ds {m} x) = suc (depth m x)

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc k + m = suc (k + m)

abbrev v : Vec ℕ (suc (suc (suc zero)))
v = cons {n = suc (suc zero)} zero (cons {n = suc zero} (suc zero) (cons {n = zero} (suc (suc zero)) nil))

-- v[2] + depth 2 = 2 + 2
abbrev picked : ℕ
picked = lookup {A = ℕ} {n = suc (suc (suc zero))} v (fs {n = suc (suc zero)} (fs {n = suc zero} (fz {n = zero}))) + depth (suc (suc zero)) (ds {m = suc zero} (ds {m = zero} d0))
