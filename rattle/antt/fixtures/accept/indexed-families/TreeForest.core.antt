-- expect: accept
-- nf: three
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A mutual declaration whose sorts have DIFFERENT index telescopes — rose trees unindexed,
-- forests indexed by their length — written in the per-sort form `data A (ps) : T₁ | B : T₂`
-- (the shared form `data A | B (ps) : T` gives every sort the same declared type). The kernel
-- always allowed this (one telescope per sort, docs/kernel/signatures.md); the text format now
-- says it. Each constructor targets its own sort at that sort's indices, and a recursive
-- argument into the other sort is written at that sort's indices too.

data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Tree (A : Type 0) : Type 0 | Forest : ℕ → Type 0 where
  node  : A → (n : ℕ) → Forest A n → Tree A
  fnil  : Forest A zero
  fcons : (n : ℕ) → Tree A → Forest A n → Forest A (suc n)

add : ℕ → ℕ → ℕ
add = λ m n. elim ℕ {0} (λ _. ℕ) n (λ _ k. suc k) m

-- the number of nodes, by the one mutual eliminator (two motives, three methods)
size : (A : Type 0) → Tree A → ℕ
size = λ A t. elim Tree {0} A (λ _. ℕ) (λ _ _. ℕ)
  (λ a n f sf. suc sf)
  zero
  (λ n t st f sf. add st sf)
  t

three : ℕ
three = size ℕ (node zero (suc (suc zero))
  (fcons (suc zero) (node zero zero fnil)
  (fcons zero (node zero zero fnil) fnil)))
