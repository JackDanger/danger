-- expect: accept
-- nf: both
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Nested and repeated matches below one at a non-variable index (matches §7.9): what the outer
-- match's equations solved (the implicit `n`, the vector itself) leaves the context like a
-- determined index — a deeper match does not generalize it again and sees it at its solution —
-- so a pattern two constructors deep, a later argument split, and a second vector at the same
-- index all go through and compute.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool

data Vec (A : Type 0) : ℕ → Type 0 where
  nil  : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev vsecond : {A : Type 0} {n : ℕ} → Vec A (suc (suc n)) → A
vsecond (cons x (cons y ys)) = y

abbrev second' : {A : Type 0} {n : ℕ} → Vec A (suc n) → A
second' (cons x nil) = x
second' (cons x (cons y ys)) = y

abbrev pick : {A : Type 0} {n : ℕ} → Vec A (suc n) → Bool → Vec A (suc n) → A
pick (cons x xs) true (cons y ys) = x
pick (cons x xs) false (cons y ys) = y

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc k + m = suc (k + m)

abbrev v : Vec ℕ (suc (suc (suc zero)))
v = cons {n = suc (suc zero)} (suc zero) (cons {n = suc zero} (suc (suc zero)) (cons {n = zero} (suc (suc (suc zero))) nil))

-- 2 + 2 + 1
abbrev both : ℕ
both = vsecond {A = ℕ} {n = suc zero} v + second' {A = ℕ} {n = suc (suc zero)} v + pick {A = ℕ} {n = suc (suc zero)} v true v
