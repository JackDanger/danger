-- expect: accept
-- nf: four
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The specification's first example (matches §5.1, §11; docs/surface-syntax.md §2.3):
-- ◌+◌ by clauses on its first argument is the eliminator on ℕ with the second argument
-- generalized into the motive, and `m + n` in the body is m's induction hypothesis applied to n.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

abbrev two : ℕ
two = suc (suc zero)

abbrev four : ℕ
four = two + two
