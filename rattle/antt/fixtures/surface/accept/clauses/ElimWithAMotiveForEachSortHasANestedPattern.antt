-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- With a motive for each sort a case may have a nested constructor pattern: each constructor's method is a case tree under that sort's motive
-- (matches §12.1, §12.5).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

infixl 7 ◌*◌
abbrev ◌*◌ : ℕ → ℕ → ℕ
zero * n = zero
suc m * n = n + m * n

abbrev n1 : ℕ
n1 = suc zero

abbrev n2 : ℕ
n2 = suc n1

abbrev n3 : ℕ
n3 = suc n2

abbrev n10 : ℕ
n10 = (n2 + n3) + (n2 + n3)

mutual
  data Tree : Type 0 where
    leaf : ℕ → Tree
    node : Forest → Tree

  data Forest : Type 0 where
    nil : Forest
    cons : Tree → Forest → Forest

a : Tree → ℕ
a t = elim t as (λ _. ℕ) (λ _. ℕ) [ leaf n ↦ n | node (f → h) ↦ h | nil ↦ zero | cons (leaf n) f ↦ n | cons (node g) f ↦ zero ]
